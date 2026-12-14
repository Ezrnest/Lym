package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.elab.LogicDiagnostic
import lymc.sir.SirEffectTerminator
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class EffectGroupContractTest {
    @TempDir lateinit var root: Path

    @Test fun dependentCallbackRepliesKeepTheSelectedIndexAcrossAnInterface() {
        val provider = root.resolve("indexed").createDirectories().resolve("Box.lym")
        provider.writeText("""
            package indexed
            public inductive class Box<k: Nat>(value: Nat): Type
            public type Wrap = fun(n: Nat, other: Nat): Box<n> #nothrow #requires static { valid: n == other }
            private fun box(payload: Nat)(k: Nat, m: Nat): Box<k> #nothrow
                #requires static { agree: k == m } = Box<k>(payload)
            public fun make(payload: Nat): Wrap #nothrow = box(payload)
        """.trimIndent())
        val header = root.resolve("indexed.lymi")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), listOf(root), header) }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Entry.lym")
        val source = """
            package client
            import indexed.*
            public fun entry(payload: Nat, n: Nat, m: Nat): Box<n> #nothrow
                #requires static { agree: n == m } = make(payload)(n, m) using (valid = agree)
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(header, publication.sha256))).use { session ->
            client.writeText(source)
            val entry = session.check(listOf(client), listOf(root)).selectExport("client.entry")
            assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
            client.writeText(source.replace("Box<n>", "Box<payload>"))
            val mismatch = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(root)) }
            assertContains(mismatch.message.orEmpty(), "type mismatch")
            client.writeText(source.replace(" #requires static { agree: n == m }", "").replace(" using (valid = agree)", ""))
            val missing = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(root)) }
            assertContains(missing.message.orEmpty(), "missing static evidence for precondition 'valid'")
        }
    }

    @Test fun laterCallbackPremisesCanUseEarlierEvidenceAfterReorderingAndReplay() {
        val file = root.resolve("chained").createDirectories().resolve("Call.lym")
        val source = """
            package chained
            public type Read = fun(x: Nat, y: Nat): Nat #nothrow
                #requires static { agree: x == y } #requires static { zero: y == 0 }
                #requires static { coherent: agree == agree }
            public type Reordered = fun(a: Nat, b: Nat): Nat #nothrow
                #requires static { z: b == 0 } #requires static { p: a == b }
                #requires static { valid: p == p }
            private fun checked(a: Nat, b: Nat): Nat #nothrow
                #requires static { same: a == b } #requires static { stable: same == same } = a
            private fun invoke(f: Reordered, n: Nat, m: Nat): Nat #nothrow
                #requires static { same: n == m } #requires static { zero: m == 0 }
                #requires static { stable: same == same } =
                f(n, m) using (valid = stable, p = same, z = zero)
            public fun entry(): Nat #nothrow {
                val read: Read = checked
                return invoke(read, 0, 0)
            }
        """.trimIndent()
        val snapshot = root.resolve("chained.snapshot")
        val input = CompilationSession().use { session ->
            file.writeText(source)
            val id = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            file.writeText(source.replace("valid = stable", "valid = zero"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            file.writeText(source.replace("coherent: agree == agree", "coherent: zero == zero"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            LogicLibraryInput.localSnapshot(snapshot, id)
        }
        Files.delete(file)
        CompilationSession(listOf(input)).use { session ->
            val entry = session.checkLibraryFor("chained.entry").selectExport("chained.entry")
            assertEquals(emptySet(), entry.owner.linkedEffectNormalExitsOf(entry.name).axioms)
        }
    }

    @Test fun functionReferencesAndLambdasMustJustifyTheSameEntryConditions() {
        val file = root.resolve("entries").createDirectories().resolve("Entries.lym")
        val source = """
            package entries
            public type Action = fun(Nat): Nat #nothrow
            private fun identity(x: Nat): Nat #nothrow #requires static { ok: x == x } = x
            public fun make(): Action #nothrow = identity
        """.trimIndent()
        CompilationSession().use { session ->
            for (expression in listOf("identity", "{ x -> identity(x) }")) {
                val program = source.replace("= identity", "= $expression")
                file.writeText(program)
                session.check(listOf(file), listOf(root)).selectExport("entries.make")
                file.writeText(program.replace("x == x", "x == 0"))
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "missing static evidence for precondition 'ok'")
                file.writeText(program.replace("static { ok: x == x }", "{ x == 0 }"))
                val dynamic = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(dynamic.message.orEmpty(), if (expression == "identity") "callback refinement" else "nonthrowing")
            }
        }
    }

    @Test fun allowingExceptionsDoesNotJustifyAnExtraRuntimeCheckOnBinding() {
        val file = root.resolve("guarded").createDirectories().resolve("Entries.lym")
        val source = """
            package guarded
            public class Missing(): Exception("missing")
            public type Action = fun(n: Nat): Nat #throws Missing
            private fun identity(x: Nat): Nat #throws Missing #requires { x == 0 } = x
            private fun keep(value: Nat)(later: Nat): Nat #throws Missing #requires { later == 0 } = value
            public fun make(value: Nat): Action #nothrow = identity
        """.trimIndent()
        CompilationSession().use { session ->
            for (expression in listOf("identity", "keep(value)")) {
                val program = source.replace("= identity", "= $expression")
                file.writeText(program)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "callback refinement")
                file.writeText(program.replace("fun(n: Nat): Nat #throws Missing",
                    "fun(n: Nat): Nat #throws Missing #requires static { valid: n == 0 }"))
                session.check(listOf(file), listOf(root)).selectExport("guarded.make")
                file.writeText(program.replace("= $expression", "= { n -> $expression(n) }"))
                session.check(listOf(file), listOf(root)).selectExport("guarded.make")
            }
        }
    }

    @Test fun callerAndWorkerShareThePublicStaticCallbackPremises() {
        val file = root.resolve("premises").createDirectories().resolve("Use.lym")
        val source = """
            package premises
            public type Action = fun(x: Nat, y: Nat): Nat #nothrow
                #requires static { agree: x == y } #requires static { zero: y == 0 }
            private fun checked(a: Nat, b: Nat): Nat #nothrow #requires static { same: a == b } = a
            public fun make(): Action #nothrow = checked
            public fun apply(f: Action, m: Nat, n: Nat): Nat #nothrow
                #requires static { eq: m == n } #requires static { z: n == 0 } =
                f(m, n) using (zero = z, agree = eq)
            public fun entry(): Nat #nothrow {
                val f = make()
                return apply(f, 0, 0)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            for (expression in listOf("checked", "{ a, b -> checked(a, b) }", "{ a, b -> b }")) {
                file.writeText(source.replace("= checked", "= $expression"))
                val entry = session.check(listOf(file), listOf(root)).selectExport("premises.entry")
                assertEquals(emptySet(), entry.owner.linkedEffectNormalExitsOf(entry.name).axioms)
            }
            fun rejected(program: String, diagnostic: String) {
                file.writeText(program)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), diagnostic)
            }
            rejected(source.replace("same: a == b", "same: a == 1"), "missing static evidence for precondition 'same'")
            rejected(source.replace(" #requires static { z: n == 0 }", "").replace("zero = z, ", ""),
                "missing static evidence for precondition 'zero'")
            rejected(source.replace("zero = z", "other = z"), "unknown precondition 'other'")
            rejected(source.replace("static { zero: y == 0 }", "{ y == 0 }"), "unknown precondition 'zero'")
            file.writeText(source.replace("static { zero: y == 0 }", "{ zero: y == 0 }"))
            val supplied = session.check(listOf(file), listOf(root)).selectExport("premises.entry")
            assertEquals(emptySet(), supplied.owner.linkedEffectNormalExitsOf(supplied.name).axioms)
        }
    }

    @Test fun callbackEvidenceSurvivesPublicationAndCannotBeDroppedByAssignment() {
        val source = root.resolve("api").createDirectories().resolve("Callback.lym")
        source.writeText("""
            package api
            public type Action = fun(x: Nat): Nat #nothrow #requires static { valid: x == 0 }
            private fun keep(first: Nat)(later: Nat): Nat #nothrow #requires static { later == 0 } = first
            public fun make(x: Nat): Action #nothrow = keep(x)
        """.trimIndent())
        val header = root.resolve("api.lymi")
        val published = CompilationSession().use { it.publishInterface(listOf(source), listOf(root), header) }
        Files.delete(source)
        val client = root.resolve("client").createDirectories().resolve("Entry.lym")
        val usage = """
            package client
            import api.*
            public fun entry(x: Nat, n: Nat): Nat #nothrow #requires static { p: n == 0 } =
                make(x)(n) using (valid = p)
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(header, published.sha256))).use { session ->
            client.writeText(usage)
            val entry = session.check(listOf(client), listOf(root)).selectExport("client.entry")
            assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
            client.writeText(usage.replace(" #requires static { p: n == 0 }", "").replace(" using (valid = p)", ""))
            val missing = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(root)) }
            assertContains(missing.message.orEmpty(), "missing static evidence for precondition 'valid'")
            client.writeText("""
                package client
                import api.*
                public type Plain = fun(Nat): Nat #nothrow
                public fun forget(f: Action): Plain #nothrow = f
            """.trimIndent())
            assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(root)) }
        }
    }

    @Test fun adapterUsesOnlyMatchingFactsAndRespectsTheirPublicNames() {
        val file = root.resolve("facts").createDirectories().resolve("Call.lym")
        val source = """
            package facts
            public type First = fun(x: Nat, y: Nat): Nat #nothrow
                #requires static { x == y } #requires static { y == 0 }
            public type Second = fun(a: Nat, b: Nat): Nat #nothrow
                #requires static { zero: b == 0 } #requires static { agree: a == b }
            public fun apply(f: Second, n: Nat): Nat #nothrow
                #requires static { ok: n == 0 } = f(n, n) using (zero = ok)
            public fun reordered(f: First): Nat #nothrow = apply(f, 0)
            public fun entry(): Nat #nothrow {
                val f: First = { x, y -> x }
                return reordered(f)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val checked = session.check(listOf(file), listOf(root)).selectExport("facts.entry")
            assertEquals(emptySet(), checked.owner.linkedEffectNormalExitsOf(checked.name).axioms)
            file.writeText(source.replace("y == 0", "y == 1"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
        }
    }

    @Test fun savedMethodsAndGroupedReferencesCarryTheFinalApplicationPremise() {
        val file = root.resolve("methods").createDirectories().resolve("Cell.lym")
        val source = """
            package methods
            public type Action = fun(n: Nat): Nat #nothrow #requires static { n == 0 }
            public type Choose = fun(x: Nat)(n: Nat): Nat #nothrow #requires static { n == 0 }
            private fun keep(x: Nat)(n: Nat): Nat #nothrow #requires static { n == 0 } = x
            public class Cell(var value: Nat) {
                public fun read(n: Nat): Nat #nothrow #requires static { n == 0 } = this.value
                public fun unrestricted(n: Nat): Nat #nothrow = n
            }
            private fun method(c: Cell): Action #nothrow {
                val saved = c.read
                val alias = saved
                return alias
            }
            public fun entry(c: Cell): Nat #nothrow {
                val select: Choose = keep
                val restricted: Action = c.unrestricted
                val f = method(c)
                return select(f(0))(0)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val entry = session.check(listOf(file), listOf(root)).selectExport("methods.entry")
            assertEquals(emptySet(), entry.owner.linkedEffectNormalExitsOf(entry.name).axioms)
            for (call in listOf("select(0)(1)", "restricted(1)", "f(1)")) {
                file.writeText(source.replace("select(f(0))(0)", call))
                val missing = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(missing.message.orEmpty(), "missing static evidence")
            }
        }
    }

    @Test fun bindingAReceiverCannotDiscardAPremiseOrWidenTheCallbackBound() {
        val file = root.resolve("owners").createDirectories().resolve("Cell.lym")
        val source = """
            package owners
            public class Missing(): Exception("missing")
            public class Other(): Exception("other")
            public type Action = fun(Nat): Nat #throws Missing
            public class Cell(var value: Nat) {
                public fun inspect(n: Nat): Nat #throws Missing #requires { this.value == n } = n
            }
            public fun make(cell: Cell): Action #nothrow = cell.inspect
        """.trimIndent()
        CompilationSession().use { session ->
            val saved = source.replace("= cell.inspect", "{ val saved = cell.inspect\n return saved }")
            for (program in listOf(source, saved)) {
                file.writeText(program)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "callback refinement")
                file.writeText(program.replace("this.value == n", "n == n"))
                session.check(listOf(file), listOf(root)).selectExport("owners.make")
            }
            file.writeText(source.replace("= cell.inspect", "= { n -> cell.inspect(n) }"))
            session.check(listOf(file), listOf(root)).selectExport("owners.make")
            file.writeText(saved.replace("this.value == n", "n == n")
                .replace("return saved", "ghost val proofOnly = saved\n return proofOnly"))
            val ghost = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(ghost.message.orEmpty(), "ghost")
            file.writeText(source.replace("this.value == n", "n == n")
                .replace("fun(Nat): Nat #throws Missing", "fun(Nat): Nat #throws Other"))
            val wrong = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(wrong.message.orEmpty(), "#throws")
            file.writeText(source.replace("#requires { this.value == n }", "#requires static { ok: n == 0 }"))
            val missing = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(missing.message.orEmpty(), "missing static evidence for precondition 'ok'")
        }
    }

    @Test fun returnedMethodKeepsItsFactoryReceiptAcrossALocalAndSnapshot() {
        val file = root.resolve("owners").createDirectories().resolve("Cell.lym")
        file.writeText("""
            package owners
            public class Missing(): Exception("missing")
            public type Action = fun(Nat): Nat #throws Missing
            public class Cell(var value: Nat) {
                public fun inspect(n: Nat): Nat #throws Missing #requires { this.value == n } = n
                public fun read(n: Nat): Nat #throws Missing #requires { n == n } = this.value
            }
            private fun make(cell: Cell): Action #nothrow {
                val saved = cell.read
                return saved
            }
            private fun guarded(cell: Cell): Action #nothrow = { n -> cell.inspect(n) }
            private fun use(f: Action, n: Nat): Nat #nothrow =
                try { f(n) } catch { case caught: Exception => 0 }
            public fun entry(cell: Cell, n: Nat): Nat #nothrow {
                val f = make(cell)
                return use(f, n)
            }
            public fun guardedEntry(cell: Cell, n: Nat): Nat #nothrow {
                val f = guarded(cell)
                return use(f, n)
            }
        """.trimIndent())
        val archive = root.resolve("owners.snapshot")
        val input = CompilationSession().use {
            LogicLibraryInput.localSnapshot(archive, it.writeLocalBuildSnapshot(listOf(file), listOf(root), archive))
        }
        Files.delete(file)
        CompilationSession(listOf(input)).use { session ->
            for (name in listOf("owners.entry", "owners.guardedEntry")) {
                val entry = session.checkLibraryFor(name).selectExport(name)
                assertEquals(emptySet(), entry.owner.linkedEffectNormalExitsOf(entry.name).axioms)
            }
        }
    }

    @Test fun accessBoundsBelongToTheLastApplicationAndSurviveAPrivateWorkerAndSnapshot() {
        val provider = root.resolve("store").createDirectories().resolve("Store.lym")
        val source = """
            package store
            public class Cell(var value: Nat, var spare: Nat)
            private fun put(cell: Cell)(n: Nat): Unit #nothrow #reads {} #modifies {cell.value} {
                cell.value = n
            }
            public fun copy(from: Cell)(into: Cell): Unit #nothrow
                #reads {from.value} #modifies {into.value} = put(into)(from.value)
            public fun untouched(a: Nat)(b: Nat): Nat #nothrow #reads {} #modifies {} = a
        """.trimIndent()
        val archive = root.resolve("store.snapshot")
        val input = CompilationSession().use { session ->
            provider.writeText(source)
            val id = session.writeLocalBuildSnapshot(listOf(provider), listOf(root), archive)
            for (wrong in listOf("cell.value = n" to "cell.spare = n", "from.value)" to "from.spare)")) {
                provider.writeText(source.replace(wrong.first, wrong.second))
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(provider), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#reads/#modifies")
            }
            LogicLibraryInput.localSnapshot(archive, id)
        }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Use.lym")
        val usage = """
            package client
            import store.*
            public fun use(a: Cell, b: Cell): Nat #nothrow #reads {a.value} #modifies {b.value} {
                val save = copy(a)
                save(b)
                return untouched(1)(2)
            }
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(usage)
            compiler.check(listOf(client), listOf(root)).selectExport("client.use")
            client.writeText(usage.replace("save(b)", "save(a)"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
            assertContains(failure.message.orEmpty(), "#modifies")
        }
    }

    @Test fun exceptionalPostconditionUsesTheActualArgumentsOfBothGroups() {
        val file = root.resolve("raise").createDirectories().resolve("Store.lym")
        val source = """
            package raise
            import lym.core.*
            public class Cell(var count: Nat)
            public fun fail(cell: Cell, selected: RuntimeException)(v: Nat): Nat
                #terminating #throws RuntimeException #ensures throws { (error == selected) ∧ (cell.count == v) } {
                cell.count = v
                throw selected
            }
            public fun use(cell: Cell, selected: RuntimeException, n: Nat): Nat {
                val write = fail(cell, selected)
                return try { write(n) } catch {
                    case caught: RuntimeException => {
                        check { (caught == selected) ∧ (cell.count == n) } by proof { @assumption() }
                        cell.count
                    }
                }
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("raise.use")
            file.writeText(source.replace("cell.count = v", "cell.count = 0"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
        }
    }

    @Test fun aGroupedFunctionReferenceKeepsEachApplicationAndItsEvidence() {
        val file = root.resolve("handles").createDirectories().resolve("Choose.lym")
        val source = """
            package handles
            private fun pick(a: Nat)(b: Nat, c: Nat): Nat #nothrow #requires static { ok: a == a } = c
            public type Pick = fun(Nat)(Nat, Nat): Nat #nothrow
            public fun make(): Pick #nothrow = pick
            public fun use(n: Nat): Nat #nothrow = make()(n)(1, 2)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("handles.use")
            file.writeText(source.replace("a == a", "a == b"))
            val missing = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(missing.message.orEmpty(), "missing static evidence for precondition 'ok'")
            file.writeText(source.replace("fun(Nat)(Nat, Nat)", "fun(Nat, Nat, Nat)"))
            val flat = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(flat.message.orEmpty(), "parameter group")
        }
    }

    @Test fun anErasedIndexIsRebasedInTheCapturedScopeAndNeverBecomesACallbackArgument() {
        val file = root.resolve("capture").createDirectories().resolve("Choose.lym")
        val source = """
            package capture
            import lym.core.*
            public type Action = fun(Nat): Nat #nothrow
            public inductive class Box<A: Type, n: Nat>(value: A): Type
            private fun read<A, n: Nat>(actual: Nat, box: Box<A,n>)(later: Nat): A #nothrow
                #requires static { ok: n == actual } = box.value
            public fun make(extra: Nat, n: Nat, box: Box<Nat,n>): Action #nothrow =
                read<Nat,n>(n, box)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val entry = session.check(listOf(file), listOf(root)).selectExport("capture.make")
            assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
            file.writeText(source.replace("read<Nat,n>(n, box)", "read<Nat,n>(extra, box)"))
            val missing = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(missing.message.orEmpty(), "outside its capture telescope")
        }
    }

    @Test fun onlyACompleteCallMayEnterTheCheckedWorker() {
        val provider = root.resolve("api").createDirectories().resolve("Pick.lym")
        provider.writeText("""
            package api
            public fun pick(a: Nat)(b: Nat)(c: Nat, d: Nat): Nat
                #requires static { same: b == d }
                #requires { agree: a == c } = b
            public fun first(a: Nat)(b: Nat): Nat #ensures { result == a } = a
        """.trimIndent())
        val archive = root.resolve("api.snapshot")
        val input = CompilationSession().use { session ->
            LogicLibraryInput.localSnapshot(archive, session.writeLocalBuildSnapshot(listOf(provider), listOf(root), archive))
        }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Entry.lym")
        val source = """
            package client
            import api.pick as choose
            import api.first
            public fun direct(x: Nat, y: Nat): Nat = choose(x)(y)(y, y)
            public fun saved(x: Nat, y: Nat): Nat {
                val partial = choose(x)
                val alias = partial
                val select = alias(y)
                return select(y, y)
            }
            public fun proved(x: Nat, y: Nat): Nat #requires static { p: x == y } =
                choose(x)(y)(y, y) using (agree = p)
            public fun post(): Nat #ensures { result == 7 } = first(7)(2)
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(root))
            for (name in listOf("direct", "saved", "proved")) {
                val entry = checked.selectExport("client.$name")
                val sir = assertNotNull(entry.owner.effectProgramOf(entry.name))
                val sites = effectTerminators(sir.blocks).toList()
                val guards = sites.filterIsInstance<SirEffectTerminator.Decide>().mapNotNull { it.runtimeGuard?.requirementIndex }
                assertEquals(if (name == "proved") emptyList() else listOf(1), guards)
                assertEquals(1, sites.filterIsInstance<SirEffectTerminator.Invoke>().size)
            }
            for ((before, after) in listOf(
                "choose(x)(y)(y, y)" to "choose(x, y, y, y)",
                "return select(y, y)" to "return select(y)(y)",
                "val partial = choose(x)" to "val partial = choose(x) using (agree = x)",
            )) {
                client.writeText(source.replace(before, after))
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
                assertContains(failure.message.orEmpty(), "parameter group")
            }
            client.writeText(source.replace("return select(y, y)", "return select(y, x)"))
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
        }
    }

    @Test fun publishedGroupPreservesTheGenericTypeAndDependentIndexOfItsFirstCall() {
        val provider = root.resolve("indexed").createDirectories().resolve("Read.lym")
        provider.writeText("""
            package indexed
            import lym.core.*
            public inductive class Box<A: Type, n: Nat>(value: A): Type
            public fun read<A>(fallback: A, index: Nat)(held: Box<A,index>, requested: Nat): A #nothrow
                #requires static { same: index == requested } = held.value
        """.trimIndent())
        val header = root.resolve("indexed.lymi")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), listOf(root), header) }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Read.lym")
        val source = """
            package client
            import indexed.Box
            import indexed.read as openBox
            public fun entry(n: Nat, other: Nat, held: Box<Nat,n>): Nat #nothrow {
                val readAt = openBox(n, n)
                return readAt(held, n)
            }
            public fun direct(n: Nat, held: Box<Nat,n>): Nat #nothrow = openBox<Nat>(0, n)(held, n)
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(header, publication.sha256))).use { compiler ->
            client.writeText(source)
            val entry = compiler.check(listOf(client), listOf(root)).selectExport("client.entry")
            assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
            val mismatched = source.replace("openBox(n, n)", "openBox(n, other)")
                .replace("readAt(held, n)", "readAt(held, other)")
            client.writeText(mismatched)
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
            assertContains(failure.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun checkedPrefixCanBeReturnedOrPassedWithoutRunningItsWorker() {
        val file = root.resolve("callbacks").createDirectories().resolve("Entry.lym")
        file.writeText("""
            package callbacks
            public type Action = fun(Nat): Nat #nothrow
            private fun first<A>(a: A)(b: A): A #nothrow #ensures { result == a } = a
            private fun apply(f: Action, x: Nat): Nat #nothrow = f(x)
            public fun make(x: Nat): Action #nothrow {
                val partial = first(x)
                return partial
            }
            public fun pass(x: Nat): Nat #nothrow {
                val f: Action = first<Nat>(x)
                val partial = first(x)
                val alias = partial
                return apply(first<Nat>(4), apply(alias, f(0)))
            }
        """.trimIndent())
        CompilationSession().use { session ->
            val compilation = session.check(listOf(file), listOf(root))
            for ((function, bindings) in listOf("make" to 1, "pass" to 3)) {
                val entry = compilation.selectExport("callbacks.$function")
                val sir = assertNotNull(entry.owner.effectProgramOf(entry.name))
                val sites = effectTerminators(sir.blocks).toList()
                val factories = sites.filterIsInstance<SirEffectTerminator.BindFunction>()
                assertEquals(bindings, factories.size)
                assertEquals(if (function == "pass") listOf(0, 1, 1) else listOf(1), factories.map { it.captures.size }.sorted())
                assertEquals(emptyList(), sites.filterIsInstance<SirEffectTerminator.Invoke>().filter { it.target.value.substringBefore("\$overload").endsWith(".first") })
                assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
            }
        }
    }

    @Test fun adaptedApplicationMustProveStaticConditionsForEveryFutureArgument() {
        val file = root.resolve("adapt").createDirectories().resolve("Entry.lym")
        val source = """
            package adapt
            public type Action = fun(Nat): Nat #nothrow
            public type Two = fun(Nat): Action #nothrow
            private fun same(a: Nat, b: Nat)(later: Nat): Nat #nothrow
                #requires static { agree: a == b } = later
            private fun first(a: Nat)(b: Nat)(c: Nat): Nat #nothrow #ensures { result == a } = a
            private fun four(a: Nat)(later: Nat): Nat #nothrow #requires static { a == 4 } = a
            public fun make(x: Nat): Action #nothrow = same(x, x)
            public fun constant(): Action #nothrow = four(4)
            public fun run(): Nat #nothrow = constant()(5)
            public fun two(x: Nat): Two #nothrow = first(x)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val checked = session.check(listOf(file), listOf(root))
            for (name in listOf("make", "two", "constant", "run")) {
                val entry = checked.selectExport("adapt.$name")
                assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
            }
            file.writeText(source.replace("agree: a == b", "agree: a == later"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "missing static evidence for precondition 'agree'")
        }
    }

    @Test fun escapingPrefixCannotDropPreconditionsOrFlattenLaterApplications() {
        val file = root.resolve("bad").createDirectories().resolve("Entry.lym")
        CompilationSession().use { session ->
            for (provider in listOf(
                "fun first(a: Nat)(b: Nat): Nat #requires { a == b } = a",
                "fun first(a: Nat)(b: Nat): Nat #ensures { result == a } = a",
                "fun first(a: Nat)(b: Nat)(c: Nat): Nat #nothrow #ensures { result == a } = a",
            )) {
                val params = if ("(c: Nat)" in provider) "Nat, Nat" else "Nat"
                file.writeText("""
                    package bad
                    private $provider
                    public type Action = fun($params): Nat #nothrow
                    public fun make(x: Nat): Action #nothrow = first(x)
                """.trimIndent())
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), if ("(c: Nat)" in provider) "parameter group" else "callback")
            }
        }
    }

    @Test fun exceptionalPrefixChecksItsPublicBoundBeforeCreatingTheCallback() {
        val file = root.resolve("bounds").createDirectories().resolve("Entry.lym")
        val source = """
            package bounds
            public class Missing(): Exception("missing")
            public class Other(): Exception("other")
            public type Action = fun(Bool): Nat #throws Missing
            private fun first(a: Nat)(later: Bool): Nat #throws Missing #requires static { a == a } {
                if (later) { throw Missing() }
                return a
            }
            public fun make(x: Nat): Action #nothrow = first(x)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("bounds.make")
            file.writeText(source.replace("fun(Bool): Nat #throws Missing", "fun(Bool): Nat #throws Other"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "#throws")
        }
    }

    @Test fun standalonePostconditionMustBeEstablishedForTheFinalBody() {
        val source = root.resolve("bad").createDirectories().resolve("Bad.lym")
        source.writeText("package bad\npublic fun wrong(a: Nat)(b: Nat): Nat #ensures { result == a } = b")
        CompilationSession().use { session ->
            assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
        }
    }
}
