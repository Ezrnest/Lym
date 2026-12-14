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
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class ProofLevelQueryTest {
    @TempDir lateinit var root: Path

    private val fixtures = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
        .map { it.resolve("tests/installed-toolchain/levels") }.first { Files.isDirectory(it) }

    private fun publish(relative: String, extra: String = ""): LogicLibraryInput {
        val module = relative.substringBefore('/')
        val source = root.resolve("producer/$relative")
        source.parent.createDirectories()
        source.writeText(fixtures.resolve(relative).readText() + extra)
        val file = root.resolve("$module.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(source), listOf(root.resolve("producer")), file, module) }
        Files.delete(source)
        return LogicLibraryInput(file, publication.sha256)
    }

    private fun CompilationSession.checkClient(text: String): CheckedCompilation {
        val consumer = root.resolve("consumer")
        val file = consumer.resolve("client").createDirectories().resolve("Proof.lymx")
        file.writeText(text)
        return check(listOf(file), listOf(consumer))
    }

    private fun CompilationSession.reject(text: String, why: String) {
        val failure = assertFailsWith<LogicDiagnostic> { checkClient(text) }
        assertContains(failure.message.orEmpty(), why)
    }

    @Test fun appliesTheActualDeclarationAtTheClientsSymbolicUniverse() {
        val strategy = publish("inspect/Reverse.lymx")
        val provider = publish("binary/Relation.lymx")
        val text = fixtures.resolve("client/Relation.lymx").readText()
        CompilationSession(listOf(strategy, provider)).use { session ->
            val checked = session.checkClient(text)
            for (name in listOf("symbolic", "joined", "guarded", "concrete")) {
                val theorem = LName("client.$name")
                val report = checked.selectExport(theorem.value).owner.replayDependencies(theorem)
                assertEquals(setOf(LName("binary.swap")), report.opaqueTheorems)
                assertEquals(emptySet(), report.axioms)
            }
            session.reject(text.replace("Sort max(v,u)", "Sort imax(v,u)"), "different universe")
            session.reject(text.replace("swap<Bool>", "swap<Type>"), "different universe")
            // Both relations unfold to equality, but their declaration identities differ.
            session.reject(text.replaceFirst("related(y, x)", "similar(y, x)"), "different relation declarations")
            session.reject(text.replaceFirst("related(y, x)", "related(x, y)"), "type mismatch")
            session.checkClient(text)
        }
    }

    private val header = """
        package client
        import lym.core.*
        import lym.proof.plan.*

        universe u, v

        private type Step = ProofStep<Unit, ProofPlan>
        private fun finish(): Step = ProofStep.perform<Unit, ProofPlan>(ProofAction.refl, unit)
        private fun fail(): Step = ProofStep.fail<Unit, ProofPlan>("unexpected level view")
        private fun read(term: ProofRef, next: ProofLevel -> Step): Step =
            ProofStep.inspectHead<Unit, ProofPlan>(term, { view -> when (view) {
                case ProofHead.sort(l) => next(l)
                case _ => fail()
            } })
        private fun levelOf(a: ProofRef, next: ProofLevel -> Step): Step =
            ProofStep.queryTerm<Unit, ProofPlan>(ProofTermQuery.typeOf(a), { result -> when (result) {
                case Option.some(t) => read(t, next)
                case _ => fail()
            } })
    """.trimIndent() + "\n"

    @Test fun observesAllLevelFormsAndComparesUniversallyIncludingTheZeroGuard() {
        val text = header + """
            private fun compare(a: ProofLevel, b: ProofLevel, next: Unit -> Step): Step =
                ProofStep.compareLevels<Unit, ProofPlan>(a, b, { result -> when (result) {
                    case ProofLevelOrder.equal => next(unit)
                    case _ => fail()
                } })

            private fun checkPair(a: ProofLevel, b: ProofLevel): Step =
                ProofStep.inspectLevel<Unit, ProofPlan>(a, { left -> when (left) {
                    case ProofLevelView.imax(x, y) => ProofStep.inspectLevel<Unit, ProofPlan>(b, { right -> when (right) {
                        case ProofLevelView.maximum(z, w) => compare(x, z, { _ -> compare(y, w, { _ ->
                            ProofStep.compareLevels<Unit, ProofPlan>(x, y, { relation -> when (relation) {
                                case ProofLevelOrder.incomparable => ProofStep.inspectLevel<Unit, ProofPlan>(x, { kind ->
                                    when (kind) { case ProofLevelView.parameter => finish() case _ => fail() }
                                })
                                case _ => fail()
                            } })
                        }) })
                        case _ => fail()
                    } })
                    case _ => fail()
                } })

            private fun checkOrder(a: ProofLevel, b: ProofLevel): Step =
                ProofStep.compareLevels<Unit, ProofPlan>(a, b, { forward -> when (forward) {
                    case ProofLevelOrder.atMost => ProofStep.compareLevels<Unit, ProofPlan>(b, a, { backward ->
                        when (backward) {
                            case ProofLevelOrder.atLeast => checkPair(a, b)
                            case _ => fail()
                        }
                    })
                    case _ => fail()
                } })

            @tactic private fun inspect(a: ProofRef, b: ProofRef, c: ProofRef): ProofPlan =
                proofStepping(unit, { _: Unit -> { _: ProofGoal -> levelOf(a, { lower -> levelOf(b, { upper ->
                    ProofStep.inspectLevel<Unit, ProofPlan>(upper, { view -> when (view) {
                        case ProofLevelView.successor(previous) => levelOf(c, { concrete ->
                            ProofStep.inspectLevel<Unit, ProofPlan>(concrete, { fixed -> when (fixed) {
                                case ProofLevelView.fixed(Nat.Succ(Nat.Zero())) => checkOrder(lower, previous)
                                case _ => fail()
                            } })
                        })
                        case _ => fail()
                    } })
                }) }) } })
            public theorem shapes<A: Sort imax(u,v), B: Type max(u,v)>(): Nat.Zero == Nat.Zero by proof {
                @inspect(A, B, Nat)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            session.checkClient(text)
            for ((before, after) in listOf("imax(u,v)" to "max(u,v)", "Type max(u,v)" to "Type max(v,u)",
                "Type max(u,v)" to "Sort max(u,v)", "A, B, Nat" to "A, B, Type")) {
                session.reject(text.replace(before, after), "unexpected level view")
            }
        }
    }

    @Test fun distinguishesAnUnavailableDeclarationFromAnOrdinaryLocalAndTracksImportChanges() {
        val provider = publish("binary/Relation.lymx", """

            public theorem witness(n: Nat): related(n, n) by proof { @exact(refl) }
        """.trimIndent())
        val probe = header.replace("import lym.core.*", "import lym.core.*\nimport binary.witness") + """
            private fun expected(term: ProofRef, other: ProofRef): Step =
                ProofStep.inspectHead<Unit, ProofPlan>(term, { head -> when (head) {
                    case ProofHead.hidden => ProofStep.sameDeclaration<Unit, ProofPlan>(term, term, { same -> when (same) {
                        case Option.none => ProofStep.inspectHead<Unit, ProofPlan>(other, { local -> when (local) {
                            case ProofHead.other => finish()
                            case _ => fail()
                        } })
                        case _ => fail()
                    } })
                    case _ => fail()
                } })

            @tactic private fun hidden(h: ProofRef, x: ProofRef): ProofPlan =
                proofStepping(unit, { _: Unit -> { _: ProofGoal ->
                    ProofStep.queryTerm<Unit, ProofPlan>(ProofTermQuery.typeOf(h), { result -> when (result) {
                        case Option.some(t) => expected(t, x)
                        case _ => fail()
                    } })
                } })
            public theorem concealed(n: Nat): n == n by proof { @hidden(witness(n), n) }
        """.trimIndent()
        val visible = probe.replace("import binary.witness", "import binary.*")
        CompilationSession(listOf(provider)).use { session ->
            session.checkClient(probe)
            session.reject(visible, "unexpected level view")
            session.checkClient(probe)
            session.reject(probe.replace("witness(n), n", "witness(n), Nat"), "unexpected level view")
        }
        CompilationSession(listOf(provider)).use { it.reject(visible, "unexpected level view") }
    }

    @Test fun levelHandlesExpireOnTheNextStepAndOnLeavingTheIssuingBinder() {
        val step = header + """
            private inductive class Stage: Type {
                case start: Stage
                case later(level: ProofLevel): Stage
            }
            private type Decision = ProofStep<Stage, ProofPlan>
            private fun onSort(a: ProofRef, next: ProofLevel -> Decision): Decision =
                ProofStep.queryTerm<Stage, ProofPlan>(ProofTermQuery.typeOf(a), { result -> when (result) {
                    case Option.some(t) => ProofStep.inspectHead<Stage, ProofPlan>(t, { head -> when (head) {
                        case ProofHead.sort(l) => next(l)
                        case _ => ProofStep.fail<Stage, ProofPlan>("missing sort")
                    } })
                    case _ => ProofStep.fail<Stage, ProofPlan>("missing type")
                } })
            @tactic private fun across(a: ProofRef): ProofPlan =
                proofStepping(Stage.start, { state: Stage -> { _: ProofGoal -> when (state) {
                    case Stage.start => onSort(a, { level ->
                        ProofStep.focus<Stage, ProofPlan>(1, Stage.later(level))
                    })
                    case Stage.later(saved) => onSort(a, { fresh ->
                        ProofStep.compareLevels<Stage, ProofPlan>(fresh, saved, { _ ->
                            ProofStep.perform<Stage, ProofPlan>(ProofAction.refl, state)
                        })
                    })
                } } })
            public theorem stale<A: Type u>(x: A): x == x by proof { @across(A) }
        """.trimIndent()
        val binder = header + """
            private fun finishAfterClose(x: ProofRef, saved: ProofLevel): Step =
                ProofStep.closeBinder<Unit, ProofPlan>(x, x, { result -> when (result) {
                    case Option.some(_) => ProofStep.inspectLevel<Unit, ProofPlan>(saved, { _ -> finish() })
                    case _ => fail()
                } })
            @tactic private fun leave(f: ProofRef): ProofPlan =
                proofStepping(unit, { _: Unit -> { _: ProofGoal ->
                    ProofStep.openBinder<Unit, ProofPlan>(f, { result -> when (result) {
                        case Option.some(ProofBinder.lambda(_, x, _)) =>
                            levelOf(x, { level -> finishAfterClose(x, level) })
                        case _ => fail()
                    } })
                } })
            public theorem stale<A: Type u>(x: A): x == x by proof { @leave({ t: Type u -> t }) }
        """.trimIndent()
        CompilationSession().use { session ->
            for (text in listOf(step, binder)) {
                session.reject(text, "universe level reference is outside its tactic step or binder scope")
            }
            session.checkClient(binder.replace("ProofStep.inspectLevel<Unit, ProofPlan>(saved, { _ -> finish() })", "finish()"))
        }
    }
}
