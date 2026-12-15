package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class IndexedTacticTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val tests = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
        .map { it.resolve("tests") }.first { Files.isDirectory(it.resolve("installed-toolchain/indexed")) }
    private val indexed = tests.resolve("installed-toolchain/indexed")
    private val formal = tests.resolve("installed-toolchain/formalization")

    private fun publish(relative: String, text: String = indexed.resolve(relative).readText()): LogicLibraryInput {
        val module = relative.substringBeforeLast('/').replace('/', '.')
        val input = source(relative, text)
        val library = root.resolve("$module.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(input), roots, library, module) }
        Files.delete(input)
        return LogicLibraryInput(library, publication.sha256)
    }

    @Test fun generatedBranchesRespectBothFieldsOuterHypothesesAndGeneralizedParameters() {
        val inputs = listOf(publish("induction/Index.lymx"), publish("balanced/Tree.lymx"))
        val text = indexed.resolve("client/Mirror.lymx").readText()
        val file = source("client/Mirror.lymx", text)
        CompilationSession(inputs).use { session ->
            val log = LogicObservations(recordTactics = true)
            val checked = session.inspect(listOf(file), roots, log)
            fun dependencies(name: String): Set<LName> {
                val theorem = LName("client.$name")
                val report = checked.selectExport(theorem.value).owner.replayDependencies(theorem)
                assertEquals(emptySet(), report.axioms)
                return report.opaqueTheorems
            }
            for (name in listOf("generated", "handwritten", "explicit", "generalized", "nested")) {
                assertEquals(setOf(LName("balanced.join")), dependencies(name), name)
            }
            for (name in listOf("fixed", "innerEquation", "atFork")) {
                assertEquals(emptySet(), dependencies(name), name)
            }
            val traces = checkNotNull(log.tacticTrace)
            assertEquals(5, traces.size)
            for (trace in traces.dropLast(1)) {
                assertEquals(listOf("induct", "exact"), trace.events.map { it.operation })
                assertEquals("balanced.Tree.fork", trace.events.last().branch)
            }
            assertEquals(listOf("induct"), traces.last().events.map { it.operation })
            fun reject(before: String, after: String, message: String, location: String = before) {
                val changed = text.replaceFirst(before, after)
                file.writeText(changed)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(failure.message.orEmpty(), message)
                assertEquals(text.lines().indexOfFirst { location in it } + 1, failure.span.start.line)
            }
            reject("tree, dependentJoin<A>", "tree, join<A>", "type mismatch")
            reject("tree, join<A>", "tree, dependentJoin<A>", "type mismatch")
            reject("@byIndex(tree, join<A>) { @exact(refl) }",
                "@byIndex(tree, join<A>) { @assumption() }", "base plan did not close")
            reject("k, left, first, right, second", "k, left, second, right, first", "type mismatch")
            reject("l, r)) == l", "l, r)) == r", "type mismatch", "theorem innerEquation")
            reject("step(k, l, r)", "step(k, r, l)", "invalid branch 'balanced.Tree.fork': type mismatch")
            file.writeText(text)
            session.check(listOf(file), roots)
        }
    }

    private fun frameWith(extra: String): LogicLibraryInput {
        val provider = listOf("Frame", "Transfer", extra).map { file ->
            val name = "frame/$file.lymx"
            source(name, indexed.resolve(name).readText())
        }
        val archive = root.resolve("frame.lymlib")
        val issued = CompilationSession().use { it.publishInterface(provider, roots, archive, "frame") }
        provider.forEach(Files::delete)
        return LogicLibraryInput(archive, issued.sha256)
    }

    @Test fun mutualInductionAbstractsBothCompoundIndicesBeforeRemovingTheFields() {
        val tactics = "companions/Induct.lymx"
        val inputs = listOf(publish(tactics, formal.resolve("provider/$tactics").readText()), frameWith("Conversation"))
        val path = "client/Conversation.lymx"
        val text = indexed.resolve(path).readText()
        val file = source(path, text)
        CompilationSession(inputs).use { session ->
            val log = LogicObservations(recordTactics = true)
            val checked = session.inspect(listOf(file), roots, log)
            for (name in listOf("restored", "planned", "selected", "higher", "counted", "quoted", "plain")) {
                val target = LName("client.$name")
                val proof = checked.selectExport(target.value).owner.replayDependencies(target)
                assertEquals(emptySet(), proof.axioms)
                val pending = if (name == "restored") setOf(LName("frame.mapAppend"), LName("frame.mapReply")) else emptySet()
                assertEquals(pending, proof.opaqueTheorems)
            }
            val trace = checkNotNull(log.tacticTrace).single { it.tactic == "simplifyInduction" }
            assertEquals(listOf("frame.Conversation.append", "frame.Message.reply"),
                trace.events.filter { it.operation == "simp" }.map { it.branch })
            assertEquals(5, trace.events.count { it.operation == "refl" })
            val selected = checkNotNull(log.tacticTrace).single { it.tactic == "selectCases" }
            assertEquals(listOf("frame.Message.reply"),
                selected.events.filter { it.operation == "refl" }.map { it.branch })
            fun reject(before: String, after: String, reason: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), reason)
            }
            val hypothesis = "mapMessage(keep<A>, entry) == entry"
            for (captured in listOf("prior", "k", "i", "j")) {
                reject(hypothesis, "$captured == $captured", "depends on a different constructor field")
            }
            reject("@rewrite(incoming)", "@rewrite(earlier)", "pattern did not match")
            reject("case Message.sent(i, j, x, y) => @exact(refl)", "", "missing constructor case 'frame.Message.sent'")
            reject("Header.pair(left, right), Direction.receive(left, right)>): Piece",
                "Header.pair(left, right), Direction.send(left, right)>): Piece", "missing constructor case 'frame.Message.sent'")
            reject("y, quoted) => y", "y, quoted) => x", "type mismatch")
            reject("with quote => @exact(quote)", "with quote => @exact(refl)", "type mismatch")
            reject("replies<A, k>(prior)", "replies<A, n>(prior)", "index does not match the smaller field")
            reject("Pair(8, 1)", "Pair(8, 0)", "type mismatch")
            file.writeText(text)
            session.check(listOf(file), roots)
        }
    }

    @Test fun abstractingAnIndexUnderABinderDoesNotPickBetweenIdenticalSlots() {
        val text = """
            package slots
            import lym.core.*

            mutual {
                public inductive class Box: Type {
                    case wrap<k: Nat>(item: Cell<Nat.Succ(k), 0>): Box
                }
                public inductive class Cell<i: Nat, j: Nat>: Type {
                    case stop: Cell<1, 0>
                    case next(box: Box): Cell<0, 1>
                }
            }

            public theorem enclosed(box: Box, P: Prop, ok: P): P by proof {
                @induct(box) {
                    case Box.wrap(k, item) with inside: (other: Nat) -> item == item => @exact(ok)
                    case Cell.stop => {
                        @intro(n)
                        @exact(refl)
                    }
                    case Cell.next(b) with earlier => {
                        @intro(n)
                        @exact(refl)
                    }
                }
            }
        """.trimIndent()
        val file = source("slots/Types.lymx", text)
        clientSession().use { session ->
            session.check(listOf(file), roots)
            file.writeText(text.replace("Cell<Nat.Succ(k), 0>", "Cell<Nat.Succ(k), Nat.Succ(k)>"))
            val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
            assertContains(error.message.orEmpty(), "depends on a different constructor field")
        }
    }

    @Test fun indexedMotiveSubstitutionKeepsTheRecursiveCallForRuleInference() {
        val library = frameWith("History")
        val name = "client/History.lymx"
        val text = indexed.resolve(name).readText()
        val file = source(name, text)
        CompilationSession(listOf(library)).use { session ->
            fun checkRule(rule: String) {
                file.writeText(text.replace("recordMap(f, event, prior)", rule))
                val checked = session.check(listOf(file), roots)
                val theorem = LName("client.countMap")
                val dependencies = checked.selectExport(theorem.value).owner.replayDependencies(theorem)
                assertEquals(setOf(LName("frame.recordMap")), dependencies.opaqueTheorems)
                assertEquals(emptySet(), dependencies.axioms)
            }
            checkRule("recordMap(f, event, prior)")
            checkRule("recordMap")
            fun reject(before: String, after: String, message: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), message)
            }
            reject("collect<t, k, e>", "collect<a, b, c>", "index does not match the smaller field")
            reject("count(relabel(f, log)) == count(log)", "count(log) == count(log)", "pattern did not match")
            reject("congrArg(Succ, count(relabel(f, prior)), count(prior), ih)", "refl", "type mismatch")
            reject("1, 9, 0, 8", "1, 8, 0, 9", "type mismatch")
            checkRule("recordMap<A, B, a, b, c, t, k, e>(f, event, prior)")
        }
    }

    @Test fun generatedInductionSkipsOnlyProvablyDisjointConstructorsAtNestedOrLiteralIndices() {
        val tactic = publish("induction/Fixed.lymx")
        val text = """
            package client
            import lym.core.*
            import lym.core.Nat.Succ
            import balanced.*
            import induction.byBranch
            public theorem deep<A: Type 1, n: Nat>(p: Prop, h: p, tree: Tree<A, Succ(Succ(n))>): p by proof {
                @byBranch(tree)
            }
            public theorem literal<A: Type 1>(p: Prop, h: p, tree: Tree<A, 4>): p by proof {
                @byBranch(tree)
            }
        """.trimIndent()
        val file = source("client/Fixed.lymx", text)
        CompilationSession(listOf(tactic, publish("balanced/Tree.lymx"))).use { session ->
            fun branches() = LogicObservations(recordTactics = true).let { log ->
                session.inspect(listOf(file), roots, log)
                checkNotNull(log.tacticTrace).map { trace ->
                    trace.events.filter { it.operation == "assumption" }.map { it.branch }
                }
            }
            val fork = listOf("balanced.Tree.fork")
            assertEquals(listOf(fork, fork), branches())
            file.writeText(text.replace("Succ(Succ(n))", "n"))
            assertEquals(listOf(listOf("balanced.Tree.leaf") + fork, fork), branches())
        }
    }

    @Test fun dependentHeaderConstrainsThePayloadAndTheGeneratedProofBranches() {
        val inputs = listOf(publish("induction/Fixed.lymx"), publish("frame/Frame.lymx"))
        val text = indexed.resolve("client/Frame.lymx").readText()
        val file = source("client/Frame.lymx", text)
        CompilationSession(inputs).use { session ->
            val log = LogicObservations(recordTactics = true)
            val checked = session.inspect(listOf(file), roots, log)
            val name = LName("client.secondIndex")
            val dependencies = checked.selectExport(name.value).owner.replayDependencies(name)
            assertEquals(emptySet(), dependencies.axioms)
            assertEquals(setOf(LName("frame.pieceIndex")), dependencies.opaqueTheorems)
            assertEquals(listOf(listOf("data"), listOf("end", "data"), listOf("empty", "end", "data")),
                checkNotNull(log.tacticTrace).map { trace ->
                    trace.events.filter { it.operation == "assumption" }.map { it.branch?.substringAfterLast('.') }
                })
            fun reject(before: String, after: String, message: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), message)
            }
            reject("x, y) => y", "x, y) => x", "type mismatch")
            reject("pieceIndex<A, j>(y)", "pieceIndex<A, i>(x)", "type mismatch")
            reject("p: Frame<A, Stage.active, Header.done>", "p: Frame<A, Stage.waiting, Header.idle>", "type mismatch")
            file.writeText(text)
            session.check(listOf(file), roots)
        }
    }

    @Test fun bothDimensionsControlReachabilityAndTheResultFamily() {
        val inputs = listOf(publish("induction/Fixed.lymx"), publish("grid/Mark.lymx"))
        val text = indexed.resolve("client/Grid.lymx").readText()
        val file = source("client/Grid.lymx", text)
        CompilationSession(inputs).use { session ->
            val log = LogicObservations(recordTactics = true)
            val checked = session.inspect(listOf(file), roots, log)
            val name = LName("client.inside")
            val dependencies = checked.selectExport(name.value).owner.replayDependencies(name)
            assertEquals(emptySet(), dependencies.axioms)
            assertEquals(setOf(LName("grid.readInterior")), dependencies.opaqueTheorems)
            val all = listOf("origin", "vertical", "horizontal", "interior")
            assertEquals(listOf(listOf("interior"), listOf("vertical", "interior"), listOf("origin", "interior"), all,
                listOf("interior")),
                checkNotNull(log.tacticTrace).map { trace ->
                    trace.events.filter { it.operation == "assumption" }.map { it.branch?.substringAfterLast('.') }
                })
            fun reject(before: String, after: String, message: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), message)
            }
            reject("readInterior<A, i, j>", "readInterior<A, j, i>", "type mismatch")
            reject("i, Succ(j), x", "i, j, x", "type mismatch")
            reject("@intro(valid)", "@exact(h)", "unknown logical name 'h'")
            reject("first)): Q(Succ(r), Succ(c), p, first)", "first)): Q(Succ(r), Succ(c), p, second)", "type mismatch")
            reject("p, first) by proof {\n    @byBranch(p)", "p, second) by proof {\n    @byBranch(p)",
                "no local evidence proves the goal")
            reject("Mark.interior(i, j, a) => x", "Mark.interior(i, j, a) => w", "type mismatch")
            reject("A: Type u, n: Nat>(p: Mark<A, n, n>", "A: Type u, n: Nat, m: Nat>(p: Mark<A, n, m>",
                "missing constructor case 'grid.Mark.vertical'")
            reject("case Mark.interior(i, j, x) => Position.at<A>(Succ(i)", "case Mark.vertical(i, x) => Position.at<A>(Succ(i)",
                "constructor case 'grid.Mark.vertical' is unreachable")
            file.writeText(text)
            session.check(listOf(file), roots)
        }
    }

    @Test fun sameStrategyReadsTheActualIndexOfAnIndependentlyDefinedVector() {
        val tactic = publish("induction/Index.lymx")
        val vector = "fixture/vector/Vec.lymx"
        val data = publish(vector, tests.resolve("fixtures/language/packages/$vector").readText())
        val text = """
            package client
            import lym.core.*
            import lym.core.Nat.Zero
            import lym.core.Nat.Succ
            import fixture.vector.*
            import induction.byIndex
            universe u
            public theorem byLength<A: Type u, n: Nat>(P: Nat -> Prop, base: P(Zero),
                step: (k: Nat) -> Vec<A, k> -> P(k) -> P(Succ(k)), xs: Vec<A, n>): P(n) by proof {
                @byIndex(xs, step) { @exact(base) }
            }
        """.trimIndent()
        val file = source("client/Vector.lymx", text)
        CompilationSession(listOf(tactic, data)).use { session ->
            val name = LName("client.byLength")
            val checked = session.check(listOf(file), roots)
            assertEquals(emptySet(), checked.selectExport(name.value).owner.replayDependencies(name).opaqueTheorems)
            file.writeText(text.replace("P(k) -> P(Succ(k))", "P(k) -> P(k)"))
            val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
            assertContains(error.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun companionMotivesAreCheckedOnBothSidesOfTheMutualBlockAndOnListChildren() {
        fun library(relative: String) = publish(relative, formal.resolve("provider/$relative").readText())
        val inputs = listOf(library("companions/Induct.lymx"), library("paths/Types.lymx"), library("trees/Tree.lymx"))
        val children = formal.resolve("client/client/Children.lymx").readText()
        val paths = formal.resolve("client/client/Paths.lymx").readText()
        val treeFile = source("client/Children.lymx", children)
        val pathFile = source("client/Paths.lymx", paths)
        val files = listOf(treeFile, pathFile)
        CompilationSession(inputs).use { session ->
            val log = LogicObservations(recordTactics = true)
            val checked = session.inspect(files, roots, log)
            for (name in listOf("client.fromLeft", "client.fromRight", "client.byChildren", "client.atZero",
                "client.atOne", "client.zeroByPlan", "client.unmarkedByPlan", "client.reversed", "client.onlyZero",
                "client.noReturn", "client.onlyZeroByPlan")) {
                val report = checked.selectExport(name).owner.replayDependencies(LName(name))
                assertEquals(emptySet(), report.axioms)
                assertEquals(emptySet(), report.opaqueTheorems)
            }
            val traces = checkNotNull(log.tacticTrace)
            assertEquals(7, traces.size)
            for (trace in traces) {
                assertEquals(if (trace.tactic == "selectCases") "cases" else "inductWith", trace.events.first().operation)
            }
            assertEquals(listOf(listOf("paths.Left.zero", "paths.Left.next"), listOf("paths.Left.zero")),
                traces.filter { it.tactic == "selectCases" }.map { trace ->
                    trace.events.filter { it.operation == "refl" }.map { it.branch }
                })
            assertEquals(listOf(listOf("paths.Left.zero", "paths.Right.back"), listOf("paths.Left.zero", "paths.Left.next")),
                traces.filter { it.tactic == "commonGoal" }.map { trace ->
                    trace.events.filter { it.operation == "assumption" }.map { it.branch }
                })
            val nested = traces.single { it.tactic == "simplifyInduction" }
            assertEquals(listOf("trees.Tree.node", "lym.core.List.cons", "lym.core.List.cons"),
                nested.events.filter { it.operation == "rewrite" }.map { it.branch })
            assertEquals(listOf("trees.Tree.node", "lym.core.List.nil", "lym.core.List.cons"),
                nested.events.filter { it.operation == "refl" }.map { it.branch })
            for (trace in traces.filter { it.tactic == "paired" }) {
                assertEquals(listOf("paths.Left.zero", "paths.Left.next", "paths.Right.back"),
                    trace.events.mapNotNull { it.branch }.distinct())
            }
            fun reject(file: Path, text: String, before: String, after: String, reason: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(files, roots) }
                assertContains(error.message.orEmpty(), reason)
                assertEquals(text.lines().indexOfFirst { before.substringBefore('\n') in it } + 1, error.span.start.line)
                file.writeText(text)
            }
            reject(pathFile, paths, "@paired(start, R", "@paired(start, L", "invalid companion motive for 'paths.Right'")
            reject(pathFile, paths, "@paired(start, L", "@paired(start, R", "invalid companion motive for 'paths.Left'")
            reject(pathFile, paths, "@paired(start, L, next, back)", "@paired(start, L, next, next)", "does not match")
            reject(pathFile, paths, "case Right.back(k, tail) with ih => @exact(ok)",
                "case Right.back(k, tail) with ih => @exact(ih)", "type mismatch")
            reject(pathFile, paths, "when (x) { case Left.zero => @exact(refl) }",
                "when (x) { case Right.back(k, t) => @exact(refl) }", "not a constructor")
            reject(pathFile, paths, "when (x) { case Left.zero => @exact(refl) }", "when (x) {}",
                "missing constructor case 'paths.Left.zero'")
            reject(pathFile, paths, "when (x) {}", "when (x) { case Right.back(k, t) => @exact(t) }", "type mismatch")
            val fixed = "@induct(value) {\n        case Left.zero => @exact(ok)"
            reject(pathFile, paths, "$fixed\n        case Right.back(k, tail) with ih => @exact(ok)", fixed,
                "missing constructor case 'paths.Right.back'")
            val call = children.substringAfter("    @simplifyInduction").substringBefore("\n}")
            reject(treeFile, children, call, "(tree, { children: List<Tree<A>> -> sumSizes(children) })",
                "invalid companion motive for 'lym.core.List'")
            reject(treeFile, children, call, "(tree, { _: List<Tree<A>> -> Eq<Nat>(treeSize(tree), treeSize(tree)) })",
                "type mismatch")
            session.check(files, roots)
        }
    }

    @Test fun mixedContainersGetHypothesesOnlyForTheCheckedTraversals() {
        fun library(relative: String) = publish(relative, formal.resolve("provider/$relative").readText())
        val inputs = listOf(library("companions/Induct.lymx"), library("shapes/Tree.lymx"))
        val text = formal.resolve("client/branching/Shapes.lymx").readText()
        val file = source("branching/Shapes.lymx", text)
        CompilationSession(inputs).use { session ->
            val log = LogicObservations(recordTactics = true)
            val checked = session.inspect(listOf(file), roots, log)
            for (name in listOf("rebuilt", "planned", "children", "higher")) {
                val target = LName("branching.$name")
                val report = checked.selectExport(target.value).owner.replayDependencies(target)
                assertEquals(emptySet(), report.axioms)
                val pending = if (name == "rebuilt") setOf(LName("shapes.joinEquation")) else emptySet()
                assertEquals(pending, report.opaqueTheorems)
            }
            val trace = checkNotNull(log.tacticTrace).single()
            assertEquals("simplifyBoth", trace.tactic)
            assertEquals(listOf("shapes.Tree.join", "lym.core.List.cons", "shapes.Chain.link"),
                trace.events.filter { it.operation == "simp" }.map { it.branch })
            assertEquals(10, trace.events.count { it.operation == "refl" })
            fun reject(before: String, after: String, reason: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), reason)
            }
            for (pattern in listOf("optional(c)", "pair(p)", "layers(rows)", "indexed(n, row)")) {
                reject("case Tree.$pattern", "case Tree.$pattern with unexpected", "has only 0 induction hypotheses")
            }
            reject("case Chain.stop => @exact(refl)", "", "missing constructor case 'shapes.Chain.stop'")
            reject("right: rebuildChain(ys) == ys", "right: rebuildList(xs) == xs",
                "induction hypothesis depends on a different constructor field")
            reject("{ ys: Chain<Tree<A>> -> Eq<Chain<Tree<A>>>(rebuildChain(ys), ys) }",
                "{ ys: List<Tree<A>> -> Eq<List<Tree<A>>>(rebuildList(ys), ys) }",
                "invalid companion motive for 'shapes.Chain'")
            file.writeText(text)
            session.check(listOf(file), roots)
        }
    }

    @Test fun aPositiveOuterWrapperCannotHideANegativeInnerArgument() {
        val text = """
            package example
            import lym.core.*
            universe u
            public inductive class Box<A: Type u>(pass: A -> Nat): Type u
            public inductive class Bad<A: Type u>: Type u {
                case node(children: List<Option<Box<Bad<A>>>>): Bad<A>
            }
        """
        val error = assertFailsWith<LogicDiagnostic> { publish("example/Bad.lymx", text) }
        assertContains(error.message.orEmpty(), "non-positive argument of example.Box")
        val good = text.replace("A -> Nat", "Nat -> A")
        val checked = publish("example/Bad.lymx", good)
        val client = source("client/Use.lymx", """
            package client
            import lym.core.*
            import example.*
            public theorem ordinary<A: Type>(x: Bad<A>): x == x by proof {
                @induct(x) { case Bad.node(children) => @exact(refl) }
            }
        """)
        CompilationSession(listOf(checked)).use { session ->
            val result = session.check(listOf(client), roots)
            assertEquals(false, "example.Bad.nestedRec" in result.libraryOrigins)
            result.selectExport("client.ordinary").owner.replay(LName("client.ordinary"))
        }
    }

    @Test fun onlyContradictoryPrimaryCasesAreSkippedWhenCompanionsAreExplicit() {
        val input = publish("paths/Types.lymx", formal.resolve("provider/paths/Types.lymx").readText())
        val client = source("client/Fixed.lymx", """
            package client
            import paths.*
            import lym.core.*
            import lym.proof.plan.*
            @tactic private fun tryAll(x: ProofRef, other: ProofRef): ProofPlan =
                ProofPlan.sequencePlans([ProofPlan.sequence([ProofAction.inductionWith(x, [other])]),
                    ProofPlan.allGoals(ProofPlan.sequence([ProofAction.assumption]))])
            public theorem atZero(value: Left<Nat.Zero>, p: True): True by proof {
                @tryAll(value, { flag: Bool, _: Right<flag> -> True })
            }
            public theorem allIndices(value: Left<0>, P: Prop, ok: P): P by proof {
                @induct(value) {
                    case Left.zero => @exact(ok)
                    case Left.next(flag, tail) with ih => @exact(ih)
                    case Right.back(k, tail) with ih => @exact(ih)
                }
            }
        """)
        val log = LogicObservations(recordTactics = true)
        CompilationSession(listOf(input)).use { it.inspect(listOf(client), roots, log) }
        val branches = checkNotNull(log.tacticTrace).single().events.filter { it.operation == "assumption" }
        assertEquals(listOf("paths.Left.zero", "paths.Right.back"), branches.map { it.branch })
    }

    @Test fun generatedCompanionsFollowTheRecursorOrderAndDoNotUnlockPrivateConstructors() {
        val input = publish("data/Types.lymx", """
            package data
            import lym.core.*
            mutual {
                public inductive class First: Type { case initial: First }
                public inductive class Middle: Type { case base(x: First): Middle }
                public inductive class Last: Type { case end(x: Middle): Last }
            }
            mutual {
                public inductive class PublicPart: Type { case exposed: PublicPart }
                public inductive class PrivateChoice: Type { private case secret: PrivateChoice }
            }
            mutual {
                public inductive class Split: Prop {
                    case left: Split
                    case right: Split
                }
                public inductive class Concrete: Type { case value: Concrete }
            }
            public inductive class Hidden: Type {
                private case node(children: List<Hidden>): Hidden
            }
            public inductive class Box: Type { case box(item: Option<Box>): Box }
        """.trimIndent())
        val header = """
            package client
            import lym.core.*
            import lym.proof.plan.*
            import data.*
            @tactic private fun auto(x: ProofRef): ProofPlan =
                ProofPlan.sequencePlans([ProofPlan.sequence([ProofAction.inductionWith(x, [])]),
                    ProofPlan.allGoals(ProofPlan.sequence([ProofAction.assumption]))])
            @tactic private fun both(x: ProofRef, a: ProofRef, b: ProofRef): ProofPlan =
                ProofPlan.sequencePlans([ProofPlan.sequence([ProofAction.inductionWith(x, [a, b])]),
                    ProofPlan.allGoals(ProofPlan.sequence([ProofAction.refl]))])
        """.trimIndent()
        val text = """
            public theorem ordered(x: Middle): x == x by proof {
                @both(x, { a: First -> Eq<First>(a, a) }, { b: Last -> Eq<Last>(b, b) })
            }
            public theorem automatic(x: Middle, P: Prop, p: P): P by proof { @auto(x) }
            public theorem onlyMiddle(x: Middle): x == x by proof {
                when (x) { case Middle.base(first) => @exact(refl) }
            }
            public theorem onlyConcrete(x: Concrete): x == Concrete.value by proof {
                when (x) { case Concrete.value => @exact(refl) }
            }
        """.trimIndent()
        val client = source("client/Ordered.lymx", "$header\n$text")
        CompilationSession(listOf(input)).use { session ->
            fun check(prefix: String = header, body: String = text) {
                client.writeText("$prefix\n$body")
                session.check(listOf(client), roots)
            }
            check()
            fun reject(reason: String, prefix: String = header, body: String = text) {
                val error = assertFailsWith<LogicDiagnostic> { check(prefix, body) }
                assertContains(error.message.orEmpty(), reason)
            }
            reject("invalid companion motive for 'data.First'", header.replace("[a, b]", "[b, a]"))
            reject("expected 2 companion motives", header.replace("[a, b]", "[a]"))
            reject("cannot infer induction motive", header.replace("[a, b]", "[]"))
            reject("inaccessible", body = "public theorem hide(x: Hidden, p: True): True by proof { @auto(x) }")
            reject("inaccessible", body =
                "public theorem hide(x: PublicPart): x == x by proof { when (x) { case PublicPart.exposed => @exact(refl) } }")
            reject("type mismatch", body =
                "public ghost fun reveal(x: Concrete): Bool = when (x) { case Concrete.value => true }")
            reject("mutual induction requires all motives", header.replace("inductionWith(x, [])", "induction(x)"))
            reject("no companion motive", body = "public theorem box(x: Box, p: True): True by proof { @auto(x) }")
            check()
        }
    }
}
