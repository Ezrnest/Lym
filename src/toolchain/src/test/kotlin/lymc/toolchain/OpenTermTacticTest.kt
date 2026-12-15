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
import lymc.frontend.TacticLimits
import org.junit.jupiter.api.io.TempDir

class OpenTermTacticTest {
    @TempDir lateinit var root: Path

    private val fixture = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
        .map { it.resolve("tests/installed-toolchain/formalization") }
        .first { Files.isDirectory(it) }

    @Test fun anIndependentStrategyUsesOnlyTheCustomersVisibleFieldsAndActualTypes() {
        val producer = root.resolve("producer")
        fun publish(relative: String, extra: String = ""): LogicLibraryInput {
            val module = relative.substringBefore('/')
            val source = producer.resolve(relative)
            source.parent.createDirectories()
            source.writeText(fixture.resolve("provider/$relative").readText() + extra)
            val file = root.resolve("$module.lymlib")
            val publication = CompilationSession().use { it.publishInterface(listOf(source), listOf(producer), file, module) }
            Files.delete(source)
            return LogicLibraryInput(file, publication.sha256)
        }
        val strategy = publish("strategies/Apply.lymx")
        val algebra = publish("algebra/Monoid.lymx", """

            public ghost fun Hidden<A: Type u>(): Type u = Monoid<A>
            public ghost fun hide<A: Type u>(m: Monoid<A>): Hidden<A>() = m
        """.trimIndent())
        val consumer = root.resolve("consumer")
        val client = consumer.resolve("customer").createDirectories().resolve("Fold.lymx")
        val source = fixture.resolve("client/customer/Fold.lymx").readText() + """

            public interface Retraction<A: Type u> {
                fun retract(x: A): A
                theorem stable(x: A): retract(x) == x
            }
            public theorem later<A: Type u>(r: Retraction<A>, x: A): r.retract(x) == x by proof {
                @applyLaw(A, r, "stable", x)
            }
            public theorem large<A: Type 1>(m: Monoid<A>, x: A): m.parent.op(x, m.identity) == x by proof {
                @applyLaw(A, m, "rightUnit", x)
            }
            public theorem laterBound<A: Type 1>(r: Retraction<A>): (x: A) -> r.retract(x) == x by proof {
                @abstractLaw(r, "stable")
            }
        """.trimIndent()
        val inputs = listOf(strategy, algebra)
        CompilationSession(inputs).use { session ->
            fun check(text: String): CheckedCompilation {
                client.writeText(text)
                return session.check(listOf(client), listOf(consumer))
            }
            val checked = check(source)
            assertEquals(setOf(LName("algebra.monoidFoldAppend")), checked.selectExport("customer.groupedAppend")
                .owner.replayDependencies(LName("customer.groupedAppend")).opaqueTheorems)
            for (name in listOf("abstractRightUnit", "additionRightUnit", "multiplicationRightUnit", "later", "large",
                "everyRightUnit", "laterBound")) {
                val theorem = LName("customer.$name")
                val report = checked.selectExport(theorem.value).owner.replayDependencies(theorem)
                assertEquals(emptySet(), report.axioms)
                assertEquals(emptySet(), report.opaqueTheorems)
            }

            val abstract = """@applyLaw(A, m, "rightUnit", x)"""
            fun reject(before: String, after: String, reason: String) {
                val changed = source.replaceFirst(before, after)
                val failure = assertFailsWith<LogicDiagnostic> { check(changed) }
                assertContains(failure.message.orEmpty(), reason)
                assertEquals(source.lines().indexOfFirst { before in it } + 1, failure.span.start.line)
            }
            reject(abstract, abstract.replace("A, m", "Nat, m"), "different carrier")
            reject(abstract, abstract.replace("m,", "NatAddition,"), "does not accept this argument")
            reject(abstract, abstract.replace("m,", "hide(m),"), "no visible law")
            reject(abstract, abstract.replace("rightUnit", "missing"), "no visible law")
            reject(abstract, abstract.replace("rightUnit", "identity"), "does not accept this argument")
            reject(abstract, abstract.replace("rightUnit", "leftUnit"), "different conclusion")
            val addition = """@applyLaw(Nat, NatAddition, "rightUnit", x)"""
            reject(addition, addition.replace("NatAddition", "NatMultiplication"), "different conclusion")
            reject(abstract, """@abstractLaw(m, "rightUnit")""", "expected a binder")
            reject("""@abstractLaw(m, "rightUnit")""", """@abstractLaw(m, "leftUnit")""", "does not establish this body")
            check(source)
        }
        client.writeText(source.substringBefore("public val") + "public theorem abstractRightUnit" +
            source.substringAfter("public theorem abstractRightUnit").substringBefore("public theorem additionRightUnit"))
        val limited = assertFailsWith<LogicDiagnostic> {
            CompilationSession(TacticLimits(generation = 1), inputs).use { it.check(listOf(client), listOf(consumer)) }
        }
        assertContains(limited.message.orEmpty(), "@applyLaw failed")
        assertContains(limited.message.orEmpty(), "generation budget exhausted")
    }

    @Test fun nestedBindersWeakenOnlyTheirOwnAncestorsAndCheckTheDependentResult() {
        val client = root.resolve("client").createDirectories().resolve("Scope.lymx")
        val header = """
            package client
            import lym.core.*
            import lym.proof.plan.*
            universe u

            private fun fail(message: String): ProofStep<Unit, ProofPlan> = ProofStep.fail<Unit, ProofPlan>(message)
            private fun exact(value: ProofRef): ProofStep<Unit, ProofPlan> =
                ProofStep.perform<Unit, ProofPlan>(ProofAction.exact(value), unit)
            private fun get(query: ProofTermQuery, next: ProofRef -> ProofStep<Unit, ProofPlan>): ProofStep<Unit, ProofPlan> =
                ProofStep.queryTerm<Unit, ProofPlan>(query, { result -> when (result) {
                    case Option.some(value) => next(value)
                    case Option.none => fail("ill-typed application")
                } })
            private fun enter(term: ProofRef, next: ProofRef -> ProofRef -> ProofStep<Unit, ProofPlan>): ProofStep<Unit, ProofPlan> =
                ProofStep.openBinder<Unit, ProofPlan>(term, { result -> when (result) {
                    case Option.some(ProofBinder.pi(_, variable, body)) => next(variable)(body)
                    case _ => fail("expected pi")
                } })
            private fun leave(variable: ProofRef, body: ProofRef, next: ProofRef -> ProofStep<Unit, ProofPlan>): ProofStep<Unit, ProofPlan> =
                ProofStep.closeBinder<Unit, ProofPlan>(variable, body, { result -> when (result) {
                    case Option.some(value) => next(value)
                    case Option.none => fail("invalid abstraction")
                } })
        """.trimIndent()
        val authored = header + "\n" + """
            @tactic private fun rebuild(f: ProofRef): ProofPlan = proofStepping(unit, { _: Unit -> { _: ProofGoal ->
                get(ProofTermQuery.target, { t -> enter(t, { x -> { inner -> enter(inner, { p -> { _ ->
                    get(ProofTermQuery.apply(f, [x, p]), { evidence ->
                        leave(p, evidence, { body -> leave(x, body, exact) })
                    })
                } }) } }) })
            } })
            public theorem rebuilt<A: Type u>(P: A -> Prop, Q: A -> Prop, f: (x: A) -> (p: P(x)) -> Q(x)):
                (x: A) -> (p: P(x)) -> Q(x) by proof { @rebuild(f) }
        """.trimIndent()
        CompilationSession().use { session ->
            fun check(text: String): CheckedCompilation {
                client.writeText(text)
                return session.check(listOf(client), listOf(root))
            }
            fun reject(text: String, why: String) {
                val error = assertFailsWith<LogicDiagnostic> { check(text) }
                assertContains(error.message.orEmpty(), why)
            }
            check(authored)
            reject(authored.replace("leave(p, evidence", "leave(x, evidence"), "innermost open binder")
            reject(authored.replace("leave(p, evidence", "leave(p, p"), "invalid abstraction")
            reject(authored.replace("[x, p]", "[p, x]"), "ill-typed application")
            reject(authored.replace("leave(x, body, exact)", "exact(body)"), "close the open term binder")

            val twice = header + "\n" + """
                @tactic private fun twice(): ProofPlan = proofStepping(unit, { _: Unit -> { _: ProofGoal ->
                    get(ProofTermQuery.target, { t -> enter(t, { first -> { _ -> leave(first, first, { _ ->
                        enter(t, { second -> { _ -> leave(second, second, exact) } })
                    }) } }) })
                } })
                public theorem shadow(P: Prop): (x: P) -> P by proof { @twice() }
            """.trimIndent()
            check(twice)
            reject(twice.replace("second, second, exact", "second, first, exact"), "binder scope")
            val lambda = header + "\n" + """
                @tactic private fun copyLambda(f: ProofRef): ProofPlan = proofStepping(unit, { _: Unit -> { _: ProofGoal ->
                    ProofStep.openBinder<Unit, ProofPlan>(f, { result -> when (result) {
                        case Option.some(ProofBinder.lambda(_, x, body)) => leave(x, body, exact)
                        case _ => fail("no visible lambda")
                    } })
                } })
                public theorem rebuilt(P: Prop): (x: P) -> P by proof { @copyLambda({ x: P -> x }) }
            """.trimIndent()
            check(lambda)
            reject(lambda.replace("rebuilt(P: Prop)", "rebuilt(P: Prop, hidden: P -> P)")
                .replace("@copyLambda({ x: P -> x })", "@copyLambda(hidden)"), "no visible lambda")
            check(authored)
        }
    }

    @Test fun splitApplicationsUseTheContextOfTheQueriedTermAndDoNotUnfoldIt() {
        val client = root.resolve("client").createDirectories().resolve("Application.lymx")
        val text = """
            package client
            import lym.core.*
            import lym.proof.plan.*
            universe u
            private fun need(q: ProofTermQuery, next: ProofRef -> ProofStep<Unit, ProofPlan>): ProofStep<Unit, ProofPlan> =
                ProofStep.queryTerm<Unit, ProofPlan>(q, { found -> when (found) {
                    case Option.some(part) => next(part)
                    case Option.none => ProofStep.fail<Unit, ProofPlan>("no visible application")
                } })
            private fun finish(x: ProofRef, value: ProofRef): ProofStep<Unit, ProofPlan> =
                ProofStep.closeBinder<Unit, ProofPlan>(x, value, { result -> when (result) {
                    case Option.some(fn) => ProofStep.perform<Unit, ProofPlan>(ProofAction.exact(fn), unit)
                    case Option.none => ProofStep.fail<Unit, ProofPlan>("invalid abstraction")
                } })
            @tactic private fun rebuild(p: ProofRef, f: ProofRef): ProofPlan =
                proofStepping(unit, { _: Unit -> { _: ProofGoal -> need(ProofTermQuery.target, { target ->
                    ProofStep.openBinder<Unit, ProofPlan>(target, { binder -> when (binder) {
                        case Option.some(ProofBinder.pi(_, x, body)) =>
                            need(ProofTermQuery.functionOf(body), { head -> need(ProofTermQuery.argumentOf(body), { arg ->
                                ProofStep.sameTerm<Unit, ProofPlan>(head, p, { same -> if (same)
                                    need(ProofTermQuery.apply(f, [arg]), { value -> finish(x, value) })
                                else ProofStep.fail<Unit, ProofPlan>("different predicate") })
                            }) })
                        case _ => ProofStep.fail<Unit, ProofPlan>("expected binder")
                    } })
                }) } })
            public theorem apply<A: Type u>(P: A -> Prop, Q: A -> Prop, f: (y: A) -> P(y)):
                (x: A) -> P(x) by proof { @rebuild(P, f) }
        """.trimIndent()
        CompilationSession().use { session ->
            fun check(program: String) {
                client.writeText(program)
                session.check(listOf(client), listOf(root))
            }
            fun reject(program: String, message: String) {
                val error = assertFailsWith<LogicDiagnostic> { check(program) }
                assertContains(error.message.orEmpty(), message)
            }
            check(text)
            reject(text.replace("@rebuild(P, f)", "@rebuild(Q, f)"), "different predicate")
            reject(text.replace("functionOf(body)", "functionOf(p)"), "no visible application")
            reject(text.replace("argumentOf(body)", "argumentOf(x)"), "no visible application")
            val lets = """
                @tactic private fun inspectLet(expression: ProofRef, expected: ProofRef): ProofPlan =
                    proofStepping(unit, { _: Unit -> { _: ProofGoal -> need(ProofTermQuery.zeta(expression), { app ->
                        need(ProofTermQuery.argumentOf(app), { argument ->
                            ProofStep.sameTerm<Unit, ProofPlan>(argument, expected, { same -> if (same)
                                ProofStep.perform<Unit, ProofPlan>(ProofAction.refl, unit)
                            else ProofStep.fail<Unit, ProofPlan>("different argument") })
                        })
                    }) } })
                public fun keep(n: Nat): Nat #transparent = n
                public theorem computed(x: Nat, y: Nat): x == x by proof {
                    @inspectLet({
                        val first = x
                        val second = Nat.Succ(first)
                        keep(second)
                    }, Nat.Succ(x))
                }
            """.trimIndent()
            check("$text\n$lets")
            reject("$text\n" + lets.replace("first = x", "first = y"), "different argument")
            reject("$text\n" + lets.replace("zeta(expression)", "zeta(expected)"), "no visible application")
            val shadow = """
                @tactic private fun inspect(h: ProofRef): ProofPlan =
                    proofStepping(unit, { _: Unit -> { _: ProofGoal -> need(ProofTermQuery.typeOf(h), { t ->
                        need(ProofTermQuery.argumentOf(t), { _ ->
                            ProofStep.perform<Unit, ProofPlan>(ProofAction.refl, unit)
                        })
                    }) } })
                public theorem shadow<A: Type u>(P: A -> Prop, x: A, h: P(x)):
                    (y: A) -> y == y by proof { @intro(y) @inspect(h) }
            """.trimIndent()
            check("$text\n$shadow")
            val hidden = shadow.replace("(y: A) -> y == y", "(x: A) -> x == x").replace("@intro(y)", "@intro(x)")
            reject("$text\n$hidden", "no visible application")
            reject("$text\n" + hidden.replace("argumentOf(t)", "functionOf(t)"), "no visible application")
        }
    }

    @Test fun aPublishedQueryCanReturnALargeNumberAndDistinguishSyntaxFromEta() {
        val source = root.resolve("producer/probes").createDirectories().resolve("Compute.lymx")
        source.writeText("""
            package probes
            import lym.core.*
            import lym.proof.plan.*
            import lym.text.textEqual
            private type Step = ProofStep<Unit, ProofPlan>
            private fun fail(): Step = ProofStep.fail<Unit, ProofPlan>("unexpected comparison")
            private fun finish(): Step = ProofStep.perform<Unit, ProofPlan>(ProofAction.refl, unit)

            private fun big(): Nat = Nat.Succ(4294967296)
            @tactic public fun atBig(h: ProofRef): ProofPlan = proofStepping(unit, { _: Unit -> { _: ProofGoal ->
                ProofStep.queryTerm<Unit, ProofPlan>(ProofTermQuery.natural(big()), { answer -> when (answer) {
                    case Option.some(n) => ProofStep.perform<Unit, ProofPlan>(ProofAction.exactWith(h, [n]), unit)
                    case Option.none => fail()
                } })
            } })

            @tactic public fun compare(f: ProofRef, g: ProofRef): ProofPlan = proofStepping(unit, { _: Unit -> { _: ProofGoal ->
                ProofStep.sameHeadForm<Unit, ProofPlan>(f, g, { identical ->
                    if (identical) fail()
                    else ProofStep.sameTerm<Unit, ProofPlan>(f, g, { equal -> if (equal) finish() else fail() })
                })
            } })

            @tactic public fun projectName(value: ProofRef, owner: ProofRef, field: String): ProofPlan =
                proofStepping(unit, { _: Unit -> { goal: ProofGoal -> when (goal.target()) {
                    case ProofTerm.equality(ProofTerm.application(ProofTerm.declaration(name), _), _) =>
                        if (textEqual(field, name)) ProofStep.queryTerm<Unit, ProofPlan>(ProofTermQuery.argumentOf(value),
                            { answer -> when (answer) {
                                case Option.some(receiver) => ProofStep.sameHeadForm<Unit, ProofPlan>(owner, receiver,
                                    { same -> if (same) finish() else fail() })
                                case Option.none => fail()
                            } })
                        else fail()
                    case _ => fail()
                } } })
        """.trimIndent())
        val path = root.resolve("probes.lymlib")
        val digest = CompilationSession().use { it.publishInterface(listOf(source), listOf(root.resolve("producer")), path).sha256 }
        Files.delete(source)
        val consumer = root.resolve("consumer")
        val file = consumer.resolve("client").createDirectories().resolve("Check.lymx")
        val text = """
            package client
            import probes.*
            import lym.core.*
            public inductive class Box(value: Nat): Type
            public theorem at(P: Nat -> Prop, h: (i: Nat) -> P(i)): P(4294967297) by proof { @atBig(h) }
            public theorem eta(f: Nat -> Nat, g: Nat -> Nat): f == f by proof { @compare(f, { x: Nat -> f(x) }) }
            public theorem member(x: Box, y: Box): x.value == x.value by proof { @projectName(x.value, x, "client.Box.value") }
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(path, digest))).use { session ->
            fun check(program: String): CheckedCompilation {
                file.writeText(program)
                return session.check(listOf(file), listOf(consumer))
            }
            val checked = check(text)
            checked.selectExport("client.at").owner.replay(LName("client.at"))
            assertFailsWith<LogicDiagnostic> { check(text.replace("4294967297", "1")) }
            for ((before, after) in listOf(
                "{ x: Nat -> f(x) }" to "f",
                "{ x: Nat -> f(x) }" to "g",
                "x.value, x," to "x.value, y,",
                "client.Box.value" to "client.Box.value.\$accessor",
            )) {
                val failure = assertFailsWith<LogicDiagnostic> { check(text.replace(before, after)) }
                assertContains(failure.message.orEmpty(), "unexpected comparison")
            }
        }
    }

    @Test fun queryOutputIncludesComputedPayloadsAndExcludesTheUnemittedContinuation() {
        val client = root.resolve("client").createDirectories().resolve("Payload.lymx")
        val message = "x".repeat(17_000)
        val text = """
            package client
            import lym.core.*
            import lym.proof.plan.*
            private fun key(): String = "$message"
            private fun close(): ProofStep<Unit, ProofPlan> =
                ProofStep.perform<Unit, ProofPlan>(ProofAction.refl, unit)
            private fun query(_: Unit)(_: ProofGoal): ProofStep<Unit, ProofPlan> =
                ProofStep.queryTerm<Unit, ProofPlan>(ProofTermQuery.target, { result -> when (result) {
                    case Option.some(_) => close()
                    case Option.none => ProofStep.fail<Unit, ProofPlan>("$message")
                } })
            @tactic private fun unused(): ProofPlan = proofStepping(unit, query)
            @tactic private fun computed(x: ProofRef): ProofPlan = proofStepping(unit, { _: Unit -> { _: ProofGoal ->
                ProofStep.queryTerm<Unit, ProofPlan>(ProofTermQuery.project(x, key()), { _ -> close() })
            } })
            public theorem payload(x: Nat): x == x by proof { @unused() }
        """.trimIndent()
        CompilationSession().use { session ->
            fun check(program: String) {
                client.writeText(program)
                session.check(listOf(client), listOf(root))
            }
            check(text)
            for (changed in listOf(
                text.replace("@unused()", "@computed(x)"),
                text.replace("case Option.some(_) => close()", "case Option.some(_) => ProofStep.fail<Unit, ProofPlan>(\"$message\")"),
                text.replace("proofStepping(unit, query)", "proofStepping(unit, { _: Unit -> { _: ProofGoal -> " +
                    "ProofStep.fail<Unit, ProofPlan>(\"$message\") } })"),
            )) {
                val failure = assertFailsWith<LogicDiagnostic> { check(changed) }
                assertContains(failure.message.orEmpty(), "output budget exhausted")
            }
        }
    }

    @Test fun computedHandlesExpireBeforeTheNextStepEvenWhenTheTypeStillFits() {
        val client = root.resolve("client").createDirectories().resolve("Expired.lymx")
        client.writeText("""
            package client
            import lym.core.*
            import lym.proof.plan.*

            private inductive class Stage: Type {
                case start: Stage
                case later(ref: ProofRef): Stage
            }
            private fun step(state: Stage)(_: ProofGoal): ProofStep<Stage, ProofPlan> = when (state) {
                case Stage.start => ProofStep.queryTerm<Stage, ProofPlan>(ProofTermQuery.target, { result -> when (result) {
                    case Option.none => ProofStep.fail<Stage, ProofPlan>("missing target")
                    case Option.some(saved) => ProofStep.focus<Stage, ProofPlan>(1, Stage.later(saved))
                } })
                case Stage.later(saved) => ProofStep.sameTerm<Stage, ProofPlan>(saved, saved, { _ ->
                    ProofStep.perform<Stage, ProofPlan>(ProofAction.assumption, state)
                })
            }
            @tactic public fun expired(): ProofPlan = proofStepping(Stage.start, step)
            public theorem attempted(given: True): True by proof { @expired() }
        """.trimIndent())
        val failure = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(client), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "outside the current tactic step")
    }
}
