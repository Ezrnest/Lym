package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import lymc.artifact.ArtifactIdentity
import lymc.core.CoreInterfaceEntry
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.frontend.TacticLimits
import lymc.installation.PublishedModuleInterface
import lymc.testing.testResource
import org.junit.jupiter.api.io.TempDir

class SourceTacticTest {
    @TempDir lateinit var root: Path

    @Test fun fixedSourceTacticsUseCheckedLocalReferencesAndTheReachedGoal() {
        val source = root.resolve("tactics").createDirectories().resolve("Tactics.lymx")
        val authored = """
            package tactics
            import lym.core.*
            import lym.proof.plan.*

            private fun makePlan(reference: ProofRef): ProofPlan = ProofPlan.sequence([ProofAction.exact(reference)])
            @tactic public fun closeWith(reference: ProofRef): ProofPlan = makePlan(reference)
            @tactic public fun introduce(): ProofPlan = ProofPlan.sequence([ProofAction.intro])

            public theorem finish(flag: Bool, given: flag == true, other: flag == false): flag == true by proof {
                @closeWith(given)
            }
            public theorem keep(): (flag: Bool) -> flag == flag by proof {
                @introduce()
                @exact(refl)
            }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            val tactic = LName("tactics.closeWith")
            assertNull(checked.selectExport(tactic.value).owner.executableOf(tactic))
            for (name in listOf("tactics.finish", "tactics.keep")) {
                checked.selectExport(name).owner.replay(LName(name))
            }
        }

        source.writeText(authored.replace("@closeWith(given)", "@closeWith(other)"))
        val wrongProof = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(wrongProof.message.orEmpty(), "@closeWith failed")

        source.writeText(authored.replace("@tactic public fun closeWith", "public fun closeWith"))
        val unmarked = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(unmarked.message.orEmpty(), "no checked @tactic entry")
    }

    @Test fun sourceAlternativesRestoreTheGoalBeforeTryingTheNextActionSequence() {
        val source = root.resolve("alternatives").createDirectories().resolve("Tactics.lymx")
        val authored = """
            package alternatives
            import lym.core.*
            import lym.proof.plan.*

            @tactic public fun choose(wrong: ProofRef, given: ProofRef): ProofPlan = ProofPlan.first([
                [ProofAction.intro, ProofAction.exact(wrong)],
                [ProofAction.first([
                    [ProofAction.exact(wrong)],
                    [ProofAction.sequence([ProofAction.intro, ProofAction.exact(given)])]
                ])]
            ])

            public theorem keep(flag: Bool, good: flag == true, other: flag == false):
                (unused: Nat) -> flag == true by proof { @choose(other, good) }
        """.trimIndent()
        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            checked.modules.single().replay(LName("alternatives.keep"))

            source.writeText(authored.replace("ProofAction.exact(given)", "ProofAction.exact(wrong)"))
            val failed = assertFailsWith<IllegalArgumentException> { session.check(listOf(source), listOf(root)) }
            assertContains(failed.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun transparentTacticsKeepTheirIdentityAcrossFilesAndPublishedInterfaces() {
        val producerRoot = root.resolve("producer")
        val strategies = producerRoot.resolve("strategies").createDirectories()
        val provider = strategies.resolve("Plans.lymx")
        val useInModule = strategies.resolve("Use.lymx")
        provider.writeText("""
            package strategies
            import lym.core.*
            import lym.proof.plan.*

            @tactic public fun closeWith(given: ProofRef): ProofPlan #transparent =
                ProofPlan.sequence([ProofAction.exact(given)])
            private fun privatePlan(given: ProofRef): ProofPlan =
                ProofPlan.sequence([ProofAction.exact(given)])
            @tactic public fun opaque(given: ProofRef): ProofPlan = privatePlan(given)

            private inductive class Stage: Type {
                case ready(given: ProofRef): Stage
            }
            private fun decide(state: Stage)(_: ProofGoal): ProofStep<Stage, ProofPlan> = when (state) {
                case Stage.ready(given) => ProofStep.runPlan<Stage, ProofPlan>(privatePlan(given), state, state)
            }
            @tactic public fun stepped(given: ProofRef): ProofPlan = proofStepping(Stage.ready(given), decide)
        """.trimIndent())
        useInModule.writeText("""
            package strategies
            public theorem internalUse(flag: Bool, given: flag == true): flag == true by proof { @closeWith(given) }
            public theorem internalStep(flag: Bool, given: flag == true): flag == true by proof { @stepped(given) }
        """.trimIndent())
        val interfaceFile = root.resolve("strategies.lymlib")
        val input = CompilationSession().use { session ->
            val checked = session.check(listOf(provider, useInModule), listOf(producerRoot))
            checked.modules.single().replay(LName("strategies.internalUse"))
            checked.modules.single().replay(LName("strategies.internalStep"))
            val result = session.publishInterface(listOf(provider, useInModule), listOf(producerRoot), interfaceFile)
            LogicLibraryInput(interfaceFile, result.sha256)
        }
        val contents = PublishedLogicLibrary.read(input).contents
        val published = contents.modules.getValue("strategies")
        val surface = checkNotNull(published.surface)
        val tactic = LName("strategies.closeWith")
        val opaque = LName("strategies.opaque")
        val stepped = LName("strategies.stepped")
        assertEquals(listOf(0), surface.signatures.getValue(tactic).tacticReferenceParameters)
        assertEquals(tactic, surface.core.filterIsInstance<CoreInterfaceEntry.Definition>().single().declaration.name)
        val signatures = surface.core.filterIsInstance<CoreInterfaceEntry.Signature>().associateBy { it.name }
        assertEquals(false, signatures.getValue(opaque).theorem)
        assertEquals(true, signatures.getValue(LName("strategies.internalUse")).theorem)
        assertEquals(setOf(opaque, stepped), surface.tacticImplementations.keys)
        assertEquals(true, surface.tacticImplementations.getValue(stepped).any { it is CoreInterfaceEntry.Inductives })
        Files.delete(useInModule)
        val consumerRoot = root.resolve("consumer")
        val consumer = consumerRoot.resolve("client").createDirectories().resolve("Proof.lymx")
        val client = """
            package client
            public import strategies.closeWith as selected
            import strategies.opaque
            import strategies.stepped
            import lym.proof.plan.*
            public theorem externalUse(flag: Bool, given: flag == true): flag == true by proof { @selected(given) }
            public theorem opaqueUse(flag: Bool, given: flag == true): flag == true by proof { @opaque(given) }
            public theorem steppedUse(flag: Bool, given: flag == true): flag == true by proof { @stepped(given) }
        """.trimIndent()
        consumer.writeText(client)
        CompilationSession().use { session ->
            val roots = listOf(producerRoot, consumerRoot)
            fun check() = session.check(listOf(consumer, provider), roots)
            val use = LName("client.steppedUse")
            check().selectExport(use.value).owner.replay(use)
            consumer.writeText(client.replace("import strategies.opaque", "import strategies.privatePlan"))
            assertContains(assertFailsWith<LogicDiagnostic> { check() }.message.orEmpty(), "privatePlan")
            consumer.writeText(client + "\ntheorem leak(g: ProofRef): opaque(g) == ProofPlan.sequence([ProofAction.exact(g)]) by proof { @exact(refl) }")
            assertContains(assertFailsWith<LogicDiagnostic> { check() }.message.orEmpty(), "type mismatch")
            consumer.writeText(client)
            val original = Files.readString(provider)
            val helper = "private fun privatePlan(given: ProofRef): ProofPlan ="
            provider.writeText(original.substringBefore(helper) + helper +
                original.substringAfter(helper).replaceFirst("[ProofAction.exact(given)]", "[ProofAction.intro]"))
            session.check(listOf(provider), listOf(producerRoot))
            assertContains(assertFailsWith<LogicDiagnostic> { check() }.message.orEmpty(), "@intro requires")
            provider.writeText(original)
            check().selectExport(use.value).owner.replay(use)
        }
        Files.delete(provider)
        CompilationSession(listOf(input)).use { session ->
            val checked = session.check(listOf(consumer), listOf(consumerRoot))
            for (name in listOf("client.externalUse", "client.opaqueUse", "client.steppedUse")) {
                checked.modules.single().replay(LName(name))
            }
            assertNull(checked.selectExport("client.selected").owner.executableOf(tactic))

            consumer.writeText(client.replace("import strategies.opaque", "import strategies.privatePlan"))
            val hidden = assertFailsWith<IllegalArgumentException> { session.check(listOf(consumer), listOf(consumerRoot)) }
            assertContains(hidden.message.orEmpty(), "privatePlan")

            consumer.writeText(client + "\n" + """
                theorem opaqueEquation(given: ProofRef): opaque(given) == ProofPlan.sequence([ProofAction.exact(given)])
                    by proof { @exact(refl) }
            """.trimIndent())
            val equation = assertFailsWith<LogicDiagnostic> { session.check(listOf(consumer), listOf(consumerRoot)) }
            assertContains(equation.message.orEmpty(), "type mismatch")
        }

        val thin = PublishedModuleInterface(surface.core, surface.effects, surface.signatures, surface.accessors,
            surface.ghostParameters, surface.nominalClasses, surface.pureNominalOwners, surface.purePostconditions,
            surface.constructorParameters)
        val stripped = root.resolve("without-strategies.lymlib")
        Files.write(stripped, LogicLibraryCodec.encode(contents.copy(modules = mapOf("strategies" to published.copy(surface = thin)))))
        consumer.writeText(client)
        val mismatched = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput(stripped, input.sha256))).use { it.check(listOf(consumer), listOf(consumerRoot)) }
        }
        assertContains(mismatched.message.orEmpty(), "SHA-256 does not match")
        CompilationSession(listOf(LogicLibraryInput(stripped, ArtifactIdentity.file(stripped).hex))).use { session ->
            val missing = assertFailsWith<LogicDiagnostic> { session.check(listOf(consumer), listOf(consumerRoot)) }
            assertContains(missing.message.orEmpty(), "needs a visible equation or a published compile-time implementation")
        }
    }

    @Test fun publishedGenericTacticsUseCheckedTypeUniverseAndValueArguments() {
        val producerRoot = root.resolve("producer")
        val provider = producerRoot.resolve("strategies").createDirectories().resolve("Apply.lymx")
        provider.writeText("""
            package strategies
            import lym.core.*
            import lym.proof.plan.*

            universe u
            @tactic public fun applyTo<A: Type u>(given: ProofRef, argument: ProofRef): ProofPlan #transparent =
                ProofPlan.sequence([ProofAction.exactWith(given, [argument])])

            @tactic public fun choose<A: Type u>(sample: A, given: ProofRef, body: ProofPlan, context direct: Bool): ProofPlan #transparent =
                if (direct) ProofPlan.sequence([ProofAction.exact(given)]) else body
        """.trimIndent())
        val interfaceFile = root.resolve("strategies.lymlib")
        val input = CompilationSession().use { session ->
            val result = session.publishInterface(listOf(provider), listOf(producerRoot), interfaceFile)
            LogicLibraryInput(interfaceFile, result.sha256)
        }
        Files.delete(provider)

        val consumerRoot = root.resolve("consumer")
        val consumer = consumerRoot.resolve("client").createDirectories().resolve("Proof.lymx")
        val client = """
            package client
            import lym.core.*
            public import strategies.applyTo as selected
            import strategies.choose

            public theorem inferredLevel(prefix: List<Nat>, suffix: List<Nat>, given: (tail: List<Nat>) -> tail == prefix):
                suffix == prefix by proof { @selected<List<Nat>>(given, suffix) }
            public theorem explicitLevel(prefix: List<Nat>, suffix: List<Nat>, given: (tail: List<Nat>) -> tail == prefix):
                suffix == prefix by proof { @selected.{0}<List<Nat>>(given, suffix) }
            public theorem higherLevel(given: (X: Type) -> X == Nat): Bool == Nat by proof {
                @selected.{1}<Type>(given, Bool)
            }
            public theorem explicitContext(given: True): True by proof {
                @choose<Bool>(false, given, false) { @exact(given) }
            }
            public fun implicitContext(given: True): Bool = withContext(true) {
                check { True } by proof { @choose<Bool>(false, given) { @exact(refl) } }
                true
            }
        """.trimIndent()
        consumer.writeText(client)
        CompilationSession(listOf(input)).use { session ->
            val module = session.check(listOf(consumer), listOf(consumerRoot)).modules.single()
            for (name in listOf("inferredLevel", "explicitLevel", "higherLevel", "explicitContext")) {
                module.replay(LName("client.$name"))
            }

            fun reject(original: String, replacement: String, reason: String) {
                consumer.writeText(client.replace(original, replacement))
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(consumer), listOf(consumerRoot)) }
                assertContains(failure.message.orEmpty(), reason)
            }
            reject("@selected.{0}<List<Nat>>", "@selected.{0, 0}<List<Nat>>", "wrong number of universe arguments")
            reject("@selected.{1}<Type>", "@selected.{0}<Type>", "type mismatch")
            reject("@choose<Bool>(false, given, false)", "@choose<Nat>(false, given, false)", "type mismatch")
            reject("@selected<List<Nat>>(given, suffix)", "@selected<List<Nat>>(given, true)", "type mismatch")
        }
    }

    @Test fun generatedEliminationOpensTheActualConstructorGoals() {
        val source = root.resolve("elimination").createDirectories().resolve("Proof.lymx")
        val authored = """
            package elimination
            import lym.core.*
            import lym.proof.plan.*

            @tactic private fun casesWith(subject: ProofRef, close: ProofPlan): ProofPlan =
                ProofPlan.sequencePlans([ProofPlan.sequence([ProofAction.cases(subject)]),
                    ProofPlan.allGoals(ProofPlan.complete(close))])

            @tactic private fun inductionWith(subject: ProofRef, step: ProofRef): ProofPlan =
                ProofPlan.sequencePlans([ProofPlan.sequence([ProofAction.induction(subject)]),
                    ProofPlan.allGoals(ProofPlan.complete(ProofPlan.first([
                        [ProofAction.assumption],
                        [ProofAction.apply(step), ProofAction.assumption]
                    ])))])

            private inductive class Flag: Type {
                case low: Flag
                case high: Flag
            }
            private inductive class Token<flag: Flag>: Type {
                case off: Token<Flag.low>
                case on: Token<Flag.high>
            }
            private inductive class Payload: Type { case box(given: Nat): Payload }

            public theorem split(x: Bool): x == x by proof {
                @casesWith(x) { @exact(refl) }
            }
            private theorem fixedIndex(x: Token<Flag.high>): x == Token.on by proof {
                @casesWith(x) { @exact(refl) }
            }
            private theorem keepOuter<P: Prop>(given: P, value: Payload): P by proof {
                @casesWith(value) { @assumption() }
            }
            public theorem naturalInduction(P: Nat -> Prop, base: P(Nat.Zero),
                step: (prior: Nat) -> P(prior) -> P(Nat.Succ(prior)), n: Nat): P(n) by proof {
                @inductionWith(n, step)
            }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root)).modules.single()
            checked.replay(LName("elimination.split"))
            checked.replay(LName("elimination.naturalInduction"))
        }

        source.writeText(authored.replace("ProofAction.induction(subject)", "ProofAction.cases(subject)"))
        val noHypothesis = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(noHypothesis.message.orEmpty(), "no local evidence proves the goal")
    }

    @Test fun steppingSeesTheReachedGoalAndExpiresReferencesBetweenDecisions() {
        val source = root.resolve("stepping").createDirectories().resolve("Tactics.lymx")
        val authored = """
            package stepping
            import lym.core.*
            import lym.proof.plan.*

            private fun second(locals: List<ProofLocal>): Option<ProofRef> = when (locals) {
                case List.nil => Option.none
                case List.cons(_, rest) => when (rest) {
                    case List.nil => Option.none
                    case List.cons(given, _) => Option.some(given.reference())
                }
            }
            private fun decide(state: Unit)(goal: ProofGoal): ProofStep<Unit, ProofPlan> = when (goal.target()) {
                case ProofTerm.binder(_) => ProofStep.perform<Unit, ProofPlan>(ProofAction.intro, unit)
                case _ => when (second(goal.locals())) {
                    case Option.none => ProofStep.fail<Unit, ProofPlan>("missing reached local")
                    case Option.some(given) => ProofStep.perform<Unit, ProofPlan>(ProofAction.exact(given), unit)
                }
            }
            @tactic public fun fromReachedGoal(): ProofPlan = proofStepping(unit, decide)

            private fun retain(saved: Option<ProofRef>)(goal: ProofGoal): ProofStep<Option<ProofRef>, ProofPlan> = when (saved) {
                case Option.none => ProofStep.focus<Option<ProofRef>, ProofPlan>(1, second(goal.locals()))
                case Option.some(old) => ProofStep.perform<Option<ProofRef>, ProofPlan>(ProofAction.exact(old), saved)
            }
            @tactic public fun stale(): ProofPlan = proofStepping(Option.none<ProofRef>, retain)

            private fun fromInduction(state: Unit)(goal: ProofGoal): ProofStep<Unit, ProofPlan> = when (goal.branch()) {
                case Option.none => ProofStep.fail<Unit, ProofPlan>("missing constructor branch")
                case Option.some(_) => when (goal.locals()) {
                    case List.nil => ProofStep.fail<Unit, ProofPlan>("missing recursive field")
                    case List.cons(_, rest) => when (rest) {
                        case List.nil => ProofStep.fail<Unit, ProofPlan>("missing induction hypothesis")
                        case List.cons(hypothesis, _) => when (hypothesis.origin()) {
                            case ProofLocalOrigin.inductionHypothesis(_, _, _) =>
                                ProofStep.perform<Unit, ProofPlan>(ProofAction.refl, unit)
                            case ProofLocalOrigin.ordinary => ProofStep.fail<Unit, ProofPlan>("ordinary binding is not an induction hypothesis")
                        }
                    }
                }
            }
            @tactic public fun inspectInduction(): ProofPlan = proofStepping(unit, fromInduction)

            public theorem keep(flag: Bool): (given: flag == true) -> flag == true by proof {
                @fromReachedGoal()
            }
            public theorem keepNat(n: Nat): n == n by proof {
                @induct(n) {
                    case Nat.Zero => @exact(refl)
                    case Nat.Succ(previous) with ih => @inspectInduction()
                }
            }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            for (name in listOf("stepping.keep", "stepping.keepNat")) {
                checked.selectExport(name).owner.replay(LName(name))
            }
        }

        source.writeText(authored.replace("@fromReachedGoal()", "@intro(given) @stale()"))
        val expired = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(expired.message.orEmpty(), "source tactic reference is outside the current tactic step")
    }

    @Test fun aTacticSeesTheLeafNameOfAnActualNestedPatternBinding() {
        val source = root.resolve("patternnames").createDirectories().resolve("Tactic.lymx")
        val authored = """
            package patternnames
            import lym.core.*
            import lym.proof.plan.*
            import lym.text.textEqual

            private fun named(locals: List<ProofLocal>): Option<ProofRef> = when (locals) {
                case List.nil => Option.none
                case List.cons(local, rest) => if (textEqual(local.name(), "evidence")) Option.some(local.reference()) else named(rest)
            }
            private fun decide(state: Unit)(goal: ProofGoal): ProofStep<Unit, ProofPlan> = when (named(goal.locals())) {
                case Option.some(found) => ProofStep.perform<Unit, ProofPlan>(ProofAction.exact(found), unit)
                case Option.none => ProofStep.fail<Unit, ProofPlan>("missing pattern binding named evidence")
            }
            @tactic private fun useName(): ProofPlan = proofStepping(unit, decide)
            private inductive class Inner<P: Prop>: Type { case keep(value: P): Inner<P> }
            private inductive class Outer<P: Prop>: Type { case wrap(value: Inner<P>): Outer<P> }
            private theorem extract<P: Prop>(wrapped: Outer<P>): P by proof {
                when (wrapped) { case Outer.wrap(Inner.keep(evidence)) => @useName() }
            }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            session.check(listOf(source), listOf(root))
            source.writeText(authored.replace("Inner.keep(evidence)", "Inner.keep(renamed)"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertContains(failure.message.orEmpty(), "missing pattern binding named evidence")
        }
    }

    @Test fun generatedEqualityActionsUseTheReachedGoal() {
        val source = root.resolve("equality").createDirectories().resolve("Tactics.lymx")
        val authored = """
            package equality
            import lym.core.*
            import lym.proof.plan.*

            @tactic public fun rewriteWith(reverse: Bool, rule: ProofRef, evidence: ProofRef): ProofPlan =
                proofStepping(false, { rewritten: Bool -> { _: ProofGoal ->
                    if (rewritten) ProofStep.perform<Bool, ProofPlan>(ProofAction.exact(evidence), true)
                    else if (reverse) ProofStep.perform<Bool, ProofPlan>(ProofAction.rewriteBack(rule), true)
                    else ProofStep.perform<Bool, ProofPlan>(ProofAction.rewrite(rule), true)
                } })

            @tactic public fun normalize(rule: ProofRef): ProofPlan =
                ProofPlan.sequence([ProofAction.simpOnly([rule]), ProofAction.refl])
            @tactic public fun choose(rule: ProofRef, evidence: ProofRef): ProofPlan =
                ProofPlan.first([[ProofAction.simpOnly([rule])], [ProofAction.exact(evidence)]])

            public theorem forwards(left: Bool, right: Bool, same: left == right, known: right == true): left == true by proof {
                @rewriteWith(false, same, known)
            }
            public theorem backwards(left: Bool, right: Bool, same: left == right, known: left == true): right == true by proof {
                @rewriteWith(true, same, known)
            }
            public theorem simplified(left: Bool, right: Bool, same: left == right): left == right by proof {
                @normalize(same)
            }
            public theorem noChange(left: Bool, right: Bool, flag: Bool, same: left == right, known: flag == true): flag == true by proof {
                @choose(same, known)
            }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            for (name in listOf("equality.forwards", "equality.backwards", "equality.simplified", "equality.noChange")) {
                checked.selectExport(name).owner.replay(LName(name))
            }
        }

        source.writeText(authored.replace("@rewriteWith(false, same, known)", "@rewriteWith(true, same, known)"))
        val wrongDirection = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(wrongDirection.message.orEmpty(), "pattern did not match the goal")
    }

    @Test fun ruleApplicationSpecializesEachPremiseWithTheActualEarlierEvidence() {
        val source = root.resolve("application").createDirectories().resolve("Tactics.lymx")
        val authored = """
            package application
            import lym.core.*
            import lym.proof.plan.*

            private theorem via(n: Nat, witness: n == Nat.Zero): true == true by proof { @exact(refl) }
            @tactic public fun applyNamed(): ProofPlan = ProofPlan.sequence([proofRule(via)])
            @tactic public fun applyGiven(rule: ProofRef, argument: ProofRef): ProofPlan =
                ProofPlan.sequence([ProofAction.applyWith(rule,[argument]), ProofAction.refl])
            @tactic public fun completePremise(body: ProofPlan): ProofPlan = ProofPlan.complete(body)

            public theorem manual(): true == true by proof {
                @apply(via)
                @first() {
                    @try() { @exact(1) @exact(refl) }
                    @try() { @exact(0) @exact(refl) }
                }
            }
            public theorem generated(): true == true by proof {
                @applyNamed()
                @exact(0)
                @exact(refl)
            }
            public theorem referenced(rule: (n: Nat) -> (witness: n == Nat.Zero) -> true == true): true == true by proof {
                @applyGiven(rule,Nat.Zero)
            }
            public theorem searched(n: Nat, witness: n == Nat.Zero): true == true by proof {
                @solve(via)
            }
            public theorem separated(): true == true by proof {
                @apply(via)
                @completePremise() { @exact(0) }
                @exact(refl)
            }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            for (name in listOf("manual", "generated", "referenced", "searched", "separated")) {
                val qualified = "application.$name"
                checked.selectExport(qualified).owner.replay(LName(qualified))
            }

            val wrong = authored.replace("    @exact(0)\n", "    @exact(1)\n")
            source.writeText(wrong)
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertContains(failure.message.orEmpty(), "type mismatch")
            val premiseLine = wrong.lines().indexOf("    @exact(1)") + 2
            assertEquals(premiseLine, failure.span.start.line)
        }
    }

    @Test fun rulePreviewAndLocalFamilyMatchingShareTheCurrentStep() {
        val source = root.resolve("queries").createDirectories().resolve("Tactics.lymx")
        val authored = """
            package queries
            import lym.core.*
            import lym.proof.plan.*

            private fun isZero(n: Nat): Prop #transparent = n == Nat.Zero
            private theorem via(n: Nat, witness: n == Nat.Zero): true == true by proof { @exact(refl) }

            private fun noMatch(): ProofStep<Unit, ProofPlan> =
                ProofStep.fail<Unit, ProofPlan>("expected one local zero witness with its actual argument")
            private fun useMatch(matches: List<ProofLocalMatch>): ProofStep<Unit, ProofPlan> = when (matches) {
                case List.cons(found, _) => when (found) {
                    case ProofLocalMatch.matched(witness, arguments) => when (arguments) {
                        case List.cons(n, _) => ProofStep.perform<Unit, ProofPlan>(
                            ProofAction.sequence([proofRuleAt(via,n), ProofAction.exact(witness)]), unit)
                        case _ => noMatch()
                    }
                }
                case _ => noMatch()
            }
            private fun dependentPremise(requirements: List<ProofRequirement>): Bool = when (requirements) {
                case List.cons(next, _) => when (next) {
                    case ProofRequirement.premise(_, domain) => when (domain) {
                        case ProofTerm.equality(left, _) => when (left) {
                            case ProofTerm.opaque => true
                            case _ => false
                        }
                        case _ => false
                    }
                    case _ => false
                }
                case _ => false
            }
            private fun dependentRule(requirements: List<ProofRequirement>): Bool = when (requirements) {
                case List.cons(first, rest) => when (first) {
                    case ProofRequirement.argument(_, _) => dependentPremise(rest)
                    case _ => false
                }
                case _ => false
            }
            private fun inspect(result: Option<ProofApplication>): ProofStep<Unit, ProofPlan> = when (result) {
                case Option.some(application) => when (application) {
                    case ProofApplication.matched(_, requirements, _) => if (dependentRule(requirements))
                        ProofStep.matchLocals<Unit, ProofPlan>(ProofTypePattern.family<Nat -> Prop>(isZero, []), useMatch)
                    else ProofStep.fail<Unit, ProofPlan>("expected a value argument followed by its dependent proof premise")
                }
                case _ => ProofStep.fail<Unit, ProofPlan>("rule preview did not match")
            }
            @tactic public fun fromLocal(): ProofPlan = proofStepping(unit, { _: Unit -> { _: ProofGoal ->
                ProofStep.preview<Unit, ProofPlan>(proofRule(via), inspect)
            } })

            public theorem verified(n: Nat, given: n == Nat.Zero): true == true by proof { @fromLocal() }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            val name = LName("queries.verified")
            session.check(listOf(source), listOf(root)).selectExport(name.value).owner.replay(name)

            source.writeText(authored.replace("given: n == Nat.Zero", "given: n == 1"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertContains(failure.message.orEmpty(), "expected one local zero witness with its actual argument")
        }
    }

    @Test fun goalCombinationsKeepTheEntryOrderAndActualDependencies() {
        val source = root.resolve("goals").createDirectories().resolve("Tactics.lymx")
        val authored = """
            package goals
            import lym.core.*
            import lym.math.nat.compare.natEqual
            import lym.proof.plan.*

            private theorem mixed(n: Nat, other: True, zero: n == Nat.Zero): Nat.Zero == Nat.Zero by proof { @exact(refl) }
            private theorem split(left: True, right: true == true): Nat.Zero == Nat.Zero by proof { @exact(refl) }
            private theorem reversed(left: true == true, right: True): Nat.Zero == Nat.Zero by proof { @exact(refl) }
            private theorem double(first: True, second: True): True by proof { @exact(first) }

            @tactic public fun forEveryGoal(body: ProofPlan): ProofPlan = ProofPlan.allGoals(body)
            @tactic public fun expandOrClose(): ProofPlan = ProofPlan.first([[ProofAction.refl], [proofRule(double)]])
            private fun focusStep(moved: Bool)(goal: ProofGoal): ProofStep<Bool, ProofPlan> = if (moved) {
                if (natEqual(goal.position(),2) && natEqual(goal.goalCount(),3)) ProofStep.finish<Bool, ProofPlan>
                else ProofStep.fail<Bool, ProofPlan>("second goal should retain its position in the three-goal list")
            } else ProofStep.focus<Bool, ProofPlan>(2, true)
            @tactic public fun inspectFocus(): ProofPlan = proofStepping(false, focusStep)

            public theorem independent(): Nat.Zero == Nat.Zero by proof {
                @apply(mixed)
                @inspectFocus()
                @onGoal(2) { @exact(True.intro) }
                @exact(Nat.Zero) @exact(refl)
            }
            public theorem expanded(): Nat.Zero == Nat.Zero by proof {
                @apply(split)
                @forEveryGoal() { @expandOrClose() }
                @exact(True.intro) @exact(True.intro)
            }
            public theorem restored(): Nat.Zero == Nat.Zero by proof {
                @apply(reversed)
                @first() {
                    @try() { @forEveryGoal() { @exact(refl) } }
                    @try() { @exact(refl) @exact(True.intro) }
                }
            }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            for (name in listOf("goals.independent", "goals.expanded", "goals.restored")) {
                checked.selectExport(name).owner.replay(LName(name))
            }

            source.writeText(authored.replace("@onGoal(2) { @exact(True.intro) }", "@onGoal(3) { @exact(refl) }"))
            val blocked = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertContains(blocked.message.orEmpty(), "depends on an earlier unresolved premise")
        }
    }

    @Test fun generatedSubplansResumeWithActualGoalsAndScopedReferences() {
        val source = root.resolve("subplans").createDirectories().resolve("Tactics.lymx")
        val authored = """
            package subplans
            import lym.core.*
            import lym.proof.plan.*

            private fun firstLocal(goal: ProofGoal): Option<ProofRef> = when (goal.locals()) {
                case List.nil => Option.none
                case List.cons(local, _) => Option.some<ProofRef>(local.reference())
            }
            private fun close(ref: ProofRef): ProofPlan = ProofPlan.sequence([ProofAction.exact(ref)])

            private inductive class Stage: Type {
                case start: Stage
                case reached: Stage
                case recover: Stage
                case unexpected: Stage
            }
            private fun step(child: ProofPlan, fails: Bool, stage: Stage, goal: ProofGoal): ProofStep<Stage, ProofPlan> = when (stage) {
                case Stage.start => if (fails) ProofStep.runPlan<Stage, ProofPlan>(child, Stage.unexpected, Stage.recover)
                    else ProofStep.runPlan<Stage, ProofPlan>(child, Stage.reached, Stage.unexpected)
                case Stage.reached => when (firstLocal(goal)) {
                    case Option.some(given) => ProofStep.perform<Stage, ProofPlan>(ProofAction.exact(given), Stage.reached)
                    case Option.none => ProofStep.fail<Stage, ProofPlan>("missing binding introduced by the child")
                }
                case Stage.recover => when (goal.target()) {
                    case ProofTerm.binder(_) => ProofStep.perform<Stage, ProofPlan>(ProofAction.intro, Stage.reached)
                    case _ => ProofStep.fail<Stage, ProofPlan>("failed child did not restore the binder")
                }
                case Stage.unexpected => ProofStep.fail<Stage, ProofPlan>("unexpected child result")
            }
            private fun attemptPlan(child: ProofPlan, fails: Bool): ProofPlan =
                proofStepping(Stage.start, { stage: Stage -> { goal: ProofGoal -> step(child, fails, stage, goal) } })
            @tactic public fun attempt(fails: Bool): ProofPlan {
                val introduce = ProofPlan.sequence([ProofAction.intro])
                val rejected = ProofPlan.sequencePlans([introduce, ProofPlan.sequence([ProofAction.refl])])
                return attemptPlan(if (fails) rejected else ProofPlan.firstPlan([rejected, introduce]), fails)
            }

            private inductive class ScopeStage: Type {
                case start: ScopeStage
                case sibling(saved: ProofRef): ScopeStage
                case expired: ScopeStage
                case unexpected: ScopeStage
            }
            private fun scoped(siblings: Bool, stage: ScopeStage, goal: ProofGoal): ProofStep<ScopeStage, ProofPlan> = when (stage) {
                case ScopeStage.start => when (firstLocal(goal)) {
                    case Option.some(given) => if (siblings) ProofStep.runPlan<ScopeStage, ProofPlan>(
                        ProofPlan.sequence([ProofAction.intro]), ScopeStage.sibling(given), ScopeStage.unexpected)
                    else ProofStep.runPlan<ScopeStage, ProofPlan>(close(given), ScopeStage.unexpected, ScopeStage.unexpected)
                    case Option.none => ProofStep.fail<ScopeStage, ProofPlan>("missing parent step reference")
                }
                case ScopeStage.sibling(saved) => ProofStep.runPlan<ScopeStage, ProofPlan>(close(saved), ScopeStage.unexpected, ScopeStage.expired)
                case ScopeStage.expired => ProofStep.fail<ScopeStage, ProofPlan>("sibling rejected the expired reference")
                case ScopeStage.unexpected => ProofStep.fail<ScopeStage, ProofPlan>("unexpected scoped child result")
            }
            @tactic public fun useCurrent(siblings: Bool): ProofPlan =
                proofStepping(ScopeStage.start, { stage: ScopeStage -> { goal: ProofGoal -> scoped(siblings, stage, goal) } })

            public theorem introduced(): (given: True) -> True by proof { @attempt(false) }
            public theorem restored(): (given: True) -> True by proof { @attempt(true) }
            public theorem childReference(given: True): True by proof { @useCurrent(false) }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            for (name in listOf("subplans.introduced", "subplans.restored", "subplans.childReference")) {
                checked.selectExport(name).owner.replay(LName(name))
            }
        }

        source.writeText(authored + "\n" + """
            theorem stale(given: True): (flag: Bool) -> True by proof { @useCurrent(true) }
        """.trimIndent())
        val expired = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(expired.message.orEmpty(), "sibling rejected the expired reference")

        source.writeText(Files.readString(source).replace(
            "ProofStep.runPlan<ScopeStage, ProofPlan>(close(saved), ScopeStage.unexpected, ScopeStage.expired)",
            "ProofStep.runPlanWithResult<ScopeStage, ProofPlan>(close(saved), { _ -> ScopeStage.expired })"))
        val invalid = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(invalid.message.orEmpty(), "outside the current tactic step")

        val message = "x".repeat(17_000)
        source.writeText(authored + "\n" + """
            private fun large(_: Unit)(_: ProofGoal): ProofStep<Unit, ProofPlan> = ProofStep.fail<Unit, ProofPlan>("$message")
            @tactic public fun exceedsOutput(): ProofPlan = attemptPlan(proofStepping(unit, large), true)
            theorem budget(): (given: True) -> True by proof { @exceedsOutput() }
        """.trimIndent())
        val exhausted = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(exhausted.message.orEmpty(), "source tactic output budget exhausted")
    }

    @Test fun trailingProofBlocksRunAtTheSelectedGoalWithLexicalNames() {
        val source = root.resolve("tails").createDirectories().resolve("Tactics.lymx")
        val authored = """
            package tails
            import lym.core.*
            import lym.proof.plan.*

            public type TailBody = ProofPlan
            @tactic public fun closeWith(given: ProofRef): ProofPlan = ProofPlan.sequence([ProofAction.exact(given)])
            @tactic public fun afterIntro(body: TailBody): ProofPlan =
                ProofPlan.sequencePlans([ProofPlan.sequence([ProofAction.intro]), body])
            @tactic public fun finishAfterIntro(body: ProofPlan): ProofPlan = ProofPlan.complete(afterIntro(body))
            @tactic public fun twice(body: ProofPlan): ProofPlan = ProofPlan.repeat(2, body)
            @tactic public fun chooseBody(body: TailBody, context enabled: Bool): ProofPlan =
                if (enabled) body else ProofPlan.sequence([ProofAction.refl])
            @tactic public fun ignore(body: ProofPlan): ProofPlan = ProofPlan.sequence([ProofAction.refl])
            @tactic public fun fallback(body: ProofPlan): ProofPlan =
                ProofPlan.firstPlan([body, ProofPlan.sequence([ProofAction.intro, ProofAction.assumption])])
            @tactic public fun wrong(body: ProofPlan, choose: Bool): ProofPlan = body

            public theorem captured(flag: Bool, given: flag == true): (first: True) -> (second: flag == false) -> flag == true by proof {
                @finishAfterIntro() { @intro(contrary) @closeWith(given) }
            }
            public theorem unshadowed(flag: Bool, given: flag == true): (first: True) -> (second: flag == false) -> flag == true by proof {
                @afterIntro() { @intro(given) }
                @closeWith(given)
            }
            public theorem anonymous(flag: Bool): (first: True) -> (second: flag == true) -> flag == true by proof {
                @twice() { @intro(reached) }
                @assumption()
            }
            public theorem skipped(flag: Bool): flag == flag by proof { @ignore() { @intro(notABinder) } }
            public theorem rolledBack(): (given: True) -> True by proof { @fallback() { @intro(local) @exact(refl) } }
            public theorem explicitContext(given: True): True by proof { @chooseBody(true) { @exact(given) } }
            public fun implicitContext(given: True): Bool #total = withContext(true) {
                check { True } by proof { @chooseBody() { @exact(given) } }
                true
            }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            for (name in listOf("captured", "unshadowed", "anonymous", "skipped", "rolledBack", "explicitContext")) {
                val qualified = "tails.$name"
                checked.selectExport(qualified).owner.replay(LName(qualified))
            }
        }

        fun rejection(changed: String): String {
            source.writeText(changed)
            return assertFailsWith<IllegalArgumentException> {
                CompilationSession().use { it.check(listOf(source), listOf(root)) }
            }.message.orEmpty()
        }
        assertContains(rejection(authored.replace("@assumption()", "@exact(reached)")), "reached")
        assertContains(rejection(authored + "\n" + """
            theorem invalid(flag: Bool): flag == flag by proof { @wrong(true) { @exact(refl) } }
        """.trimIndent()), "requires a final explicit ProofPlan parameter")
    }

    @Test fun trailingProofBlocksKeepOnlyActualCapturedBindingsAcrossSiblingGoals() {
        val source = root.resolve("siblingtails").createDirectories().resolve("Tactics.lymx")
        val authored = """
            package siblingtails
            import lym.core.*
            import lym.proof.plan.*

            private theorem split(first: True -> True, second: True): Nat.Zero == Nat.Zero by proof { @exact(refl) }
            private theorem splitFunctions(first: True -> True, second: True -> True): Nat.Zero == Nat.Zero by proof { @exact(refl) }
            private theorem inside(): True by proof { @exact(True.intro) }
            @tactic public fun atSecond(body: ProofPlan): ProofPlan = ProofPlan.onGoalPlan(2, body)

            public theorem globalVisible(): True by proof { @exact(inside) }
            public theorem closed(): Nat.Zero == Nat.Zero by proof {
                @apply(split)
                @intro(inside)
                @atSecond() { @exact(True.intro) }
                @exact(inside)
            }
            public theorem shared(outer: True): Nat.Zero == Nat.Zero by proof {
                @apply(splitFunctions)
                @intro(inside)
                @onGoal(2) { @intro(inside) }
                @atSecond() { @exact(outer) }
                @exact(inside)
            }
            public theorem sharedAnonymous(inside: True): Nat.Zero == Nat.Zero by proof {
                @apply(split)
                @intro(inside)
                @atSecond() { @assumption() }
                @exact(inside)
            }
            public theorem rebound(): Nat.Zero == Nat.Zero by proof {
                @apply(splitFunctions)
                @intro(inside)
                @atSecond() { @intro(inside) @exact(inside) }
                @exact(inside)
            }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            for (name in listOf("closed", "shared", "sharedAnonymous", "rebound")) {
                val qualified = "siblingtails.$name"
                checked.selectExport(qualified).owner.replay(LName(qualified))
            }

            for (proof in listOf("True.intro", "outer")) {
                source.writeText(authored.replace("@atSecond() { @exact($proof) }", "@atSecond() { @exact(inside) }"))
                val unavailable = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
                assertContains(unavailable.message.orEmpty(), "captured binding 'inside' is unavailable")
            }
        }
    }

    @Test fun publishedStrategyRetriesOnlyTheExhaustedChildAllowance() {
        val producer = root.resolve("producer")
        val provider = producer.resolve("strategies").createDirectories().resolve("Retry.lymx")
        Files.copy(heuristicFixtures.resolve("strategies/Retry.lymx"), provider)
        val archive = root.resolve("strategies.lymlib")
        val input = CompilationSession().use { session ->
            val published = session.publishInterface(listOf(provider), listOf(producer), archive, "strategies")
            LogicLibraryInput(archive, published.sha256)
        }
        Files.delete(provider)

        val consumer = root.resolve("consumer")
        val client = consumer.resolve("client").createDirectories().resolve("Retry.lymx")
        val source = testResource("client/Retry.lymx").readText()
        client.writeText(source)
        CompilationSession(listOf(input)).use { session ->
            val module = session.check(listOf(client), listOf(consumer)).modules.single()
            for (name in listOf("generated", "decoded", "restored", "progressed")) {
                val theorem = LName("client.$name")
                module.replay(theorem)
                assertEquals(emptySet(), module.axiomsOf(theorem))
            }
        }

        fun rejection(body: String, limits: TacticLimits = TacticLimits()): LogicDiagnostic {
            client.writeText(source.substringBefore("public theorem") +
                "public theorem rejected(): (p: True) -> True by proof {\n    $body\n}")
            return assertFailsWith<LogicDiagnostic> {
                CompilationSession(limits, listOf(input)).use { it.check(listOf(client), listOf(consumer)) }
            }
        }
        val mismatch = rejection("@retry(32000, 3000, 8000) { @intro(p) @intro(q) }")
        assertContains(mismatch.message.orEmpty(), "child rejected the goal")
        val both = rejection("@retry(1, 1, 8000) { @enter() } @assumption()")
        assertContains(both.message.orEmpty(), "retry failed")
        val retry = "@retry(32000, 3000, 2) { @intro(p) @assumption() }"
        // Two scheduling steps and two steps in the child. Both limits are reached on the same operation.
        for (limit in listOf(4, 7)) {
            val exhausted = rejection(retry, TacticLimits(execution = limit))
            assertContains(exhausted.message.orEmpty(), "@retry failed")
            assertContains(exhausted.message.orEmpty(), "execution budget exhausted (limit $limit")
            assertContains(exhausted.message.orEmpty(), "at goal 1/1")
            if (limit == 4) assertContains(exhausted.message.orEmpty(), "at goal 1/1: lym.core.True")
            assertEquals(Files.readAllLines(client).indexOfFirst { "@retry" in it } + 1, exhausted.span.start.line)
        }
        val limits = TacticLimits(execution = 4)
        val outer = rejection("@first() { @try() { $retry } @try() { @intro(p) @assumption() } }", limits)
        assertContains(outer.message.orEmpty(), "execution budget exhausted (limit 4")
        client.writeText(source.substringBefore("public theorem") + """
            public theorem branch(b: Bool): (p: True) -> True by proof {
                when (b) {
                    case Bool.true => { $retry }
                    case Bool.false => { @intro(p) @assumption() }
                }
            }
        """.trimIndent())
        val branch = assertFailsWith<LogicDiagnostic> {
            CompilationSession(limits, listOf(input)).use { it.check(listOf(client), listOf(consumer)) }
        }
        assertContains(branch.message.orEmpty(), "in branch lym.core.Bool.true: lym.core.True")
    }

    @Test fun scopedTacticBudgetsRecoverAndChargeTheirParent() {
        val source = root.resolve("budgets").createDirectories().resolve("Tactics.lymx")
        val authored = """
            package budgets
            import lym.core.*
            import lym.proof.plan.*

            @tactic public fun enter(): ProofPlan = ProofPlan.sequence([ProofAction.intro])
            @tactic public fun enterFour(): ProofPlan =
                ProofPlan.sequence([ProofAction.intro, ProofAction.intro, ProofAction.intro, ProofAction.intro])

            private inductive class Stage: Type {
                case start: Stage
                case recover: Stage
                case unexpected: Stage
            }
            private fun step(body: ProofPlan, stage: Stage): ProofStep<Stage, ProofPlan> = when (stage) {
                case Stage.start => ProofStep.runPlan<Stage, ProofPlan>(
                    ProofPlan.withBudget(32000, 4096, 2, body), Stage.unexpected, Stage.recover)
                case Stage.recover => ProofStep.runPlan<Stage, ProofPlan>(
                    ProofPlan.sequence([ProofAction.intro, ProofAction.intro, ProofAction.assumption]), Stage.unexpected, Stage.unexpected)
                case Stage.unexpected => ProofStep.fail<Stage, ProofPlan>("the scoped execution should have exhausted its budget")
            }
            @tactic public fun recoverExecution(body: ProofPlan): ProofPlan =
                proofStepping(Stage.start, { stage: Stage -> { _: ProofGoal -> step(body, stage) } })
            @tactic public fun recoverOutput(body: ProofPlan): ProofPlan = ProofPlan.firstPlan([
                ProofPlan.withBudget(32000, 1, 8000, body), ProofPlan.sequence([ProofAction.intro, ProofAction.assumption])
            ])
            @tactic public fun recoverGeneration(body: ProofPlan): ProofPlan = ProofPlan.firstPlan([
                ProofPlan.withBudget(1, 4096, 8000, body), ProofPlan.sequence([ProofAction.intro, ProofAction.assumption])
            ])

            @tactic public fun shared(body: ProofPlan): ProofPlan =
                ProofPlan.withBudget(32000, 4, 8000, ProofPlan.repeat(2, body))
            @tactic public fun renewed(body: ProofPlan): ProofPlan =
                ProofPlan.repeat(2, ProofPlan.withBudget(32000, 4, 8000, body))
            @tactic public fun accumulated(limit: Nat, body: ProofPlan): ProofPlan =
                ProofPlan.withBudget(32000, 4096, limit, ProofPlan.repeat(2, ProofPlan.withBudget(32000, 4096, 8000, body)))

            public theorem executionRecovered(): (first: True) -> (second: True) -> True by proof {
                @recoverExecution() { @enter() @enter() }
            }
            public theorem outputRecovered(): (given: True) -> True by proof {
                @recoverOutput() { @enter() }
            }
            public theorem generationRecovered(): (given: True) -> True by proof {
                @recoverGeneration() { @enter() }
            }
            public theorem repeats(): (first: True) -> (second: True) -> True by proof {
                @renewed() { @enter() }
                @assumption()
            }
            public theorem parentPaid(): (a: True) -> (b: True) -> (c: True) -> (d: True) ->
                (e: True) -> (f: True) -> (g: True) -> (h: True) -> True by proof {
                @accumulated(80) { @enterFour() }
                @assumption()
            }
        """.trimIndent()

        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            for (name in listOf("executionRecovered", "outputRecovered", "generationRecovered", "repeats", "parentPaid")) {
                val qualified = "budgets.$name"
                checked.selectExport(qualified).owner.replay(LName(qualified))
            }
        }

        fun rejection(changed: String): String {
            source.writeText(changed)
            return assertFailsWith<IllegalArgumentException> {
                CompilationSession().use { it.check(listOf(source), listOf(root)) }
            }.message.orEmpty()
        }
        assertContains(rejection(authored.replace("@renewed()", "@shared()")), "output budget exhausted")
        assertContains(rejection(authored.replace("@accumulated(80)", "@accumulated(8)")), "execution budget exhausted")
    }
}
