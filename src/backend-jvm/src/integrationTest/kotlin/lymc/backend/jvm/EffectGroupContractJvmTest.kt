package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.backend.jvm.application.LibrarySnapshot
import lymc.elab.LogicDiagnostic
import lymc.erasure.lowerEffectToMir
import lymc.installation.CheckedExecutable
import lymc.sir.SirEffectTerminator
import lymc.sir.effectTerminators
import lymc.testing.testResource
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.jetbrains.org.objectweb.asm.Type
import org.junit.jupiter.api.io.TempDir

class EffectGroupContractJvmTest {
    @TempDir lateinit var root: Path

    @Test fun anIssuedWorkerReopensTheActualEntryOfEveryInvocationAcrossLibraries() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("factories").createDirectories().resolve("Compose.lym")
        provider.writeText("""
            package factories
            import lym.core.*
            public class Count(var n: Nat)
            public type Op(c: Count) = fun(x: Nat): Nat #nothrow #terminating #ensures { c.n == Nat.Succ(old(c.n)) }
            public type PairOp(c: Count) = fun(x: Nat): Nat #nothrow #terminating #ensures { c.n == Nat.Succ(Nat.Succ(old(c.n))) }
            public fun compose(c: Count,f: Op<c>,g: Op<c>): PairOp<c> #nothrow #terminating = { x -> g(f(x)) }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("factory.jar"),
            listOf("factories.compose")) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("client").createDirectories().resolve("Main.lym")
        val calls = """
            package client
            import lym.core.*
            import factories.*
            public fun use(c: Count,n: Nat): Nat #nothrow #terminating #ensures { c.n == Nat.Succ(Nat.Succ(Nat.Succ(Nat.Succ(old(c.n))))) } {
                val step = compose(c,{ x -> c.n = Nat.Succ(c.n); Nat.Succ(x) },{ x -> c.n = Nat.Succ(c.n); Nat.Succ(x) })
                return step(step(n))
            }
            public fun sample(): Pair<Nat,Nat> #nothrow {
                val c = Count(9)
                val value = use(c,38)
                return (value,c.n)
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { session ->
            client.writeText(calls)
            val checked = session.check(listOf(client), listOf(clientRoot))
            val use = checked.declarationName("client.use")
            assertTrue(checked.modules.single().replayDependencies(use).axioms.isEmpty())
            for (bad in listOf(
                calls.replace("return step(step(n))", "return step(n)"),
                calls.replace("val step =", "c.n = Nat.Succ(c.n)\n                val step ="),
                calls.replaceFirst("c.n = Nat.Succ(c.n)", "c.n = n"),
            )) {
                client.writeText(bad)
                assertFailsWith<IllegalArgumentException>(bad) { session.check(listOf(client), listOf(clientRoot)) }
            }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("client.sample"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(42, 13)", runtime.display()) }
    }

    @Test fun aPublishedFactoryCanCaptureCallbacksAndItsOwnPreviousResult() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("factories").createDirectories().resolve("Compose.lym")
        provider.writeText("""
            package factories
            import lym.core.*
            public type Stage = fun(x: Nat): Nat #nothrow
            public fun compose(f: Stage,g: Stage): Stage #nothrow = { x -> g(f(x)) }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("factory.jar"),
            listOf("factories.compose")) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("client").createDirectories().resolve("Main.lym")
        client.writeText("""
            package client
            import lym.core.*
            import factories.compose
            import factories.Stage
            public class Counter(var n: Nat)
            public fun sample(): Pair<Nat,Nat> #nothrow {
                val c = Counter(0)
                val step = compose({ x -> c.n = Nat.Succ(c.n); 41 },{ x -> c.n = Nat.Succ(c.n); Nat.Succ(x) })
                val twice = compose(step,step)
                val value = twice(0)
                return (value,c.n)
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("client.sample"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(42, 4)", runtime.display()) }
    }

    @Test fun anIssuedPipelineKeepsBothExitLawsAndHandsTheActualReplyToTheSecondStage() {
        val example = testResource("examples/program-contracts/composition")
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("pipeline").createDirectories().resolve("Compose.lym")
        val body = example.resolve("pipeline/Compose.lym").readText()
        CompilationSession().use { session ->
            for (bad in listOf(
                body.replace(" using (ready(x,start,v.value,v.property))", ""),
                body.replace("second.raised(v.value,middle,e,failed)", "second.raised(v.value,before,e,failed)"),
                body.replace("second.returned(v.value,middle,z,after)", "second.returned(v.value,before,z,after)"),
            )) {
                provider.writeText(bad)
                assertFailsWith<IllegalArgumentException>(bad) { session.check(listOf(provider), listOf(providerRoot)) }
            }
        }
        provider.writeText(body)
        val (logic, library, functions) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("pipeline.jar"),
            listOf("pipeline.compose")) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(provider)
        val abi = LibrarySnapshot.read(library).exports.getValue(functions["pipeline.compose"])
        assertEquals(4, Type.getArgumentTypes(abi.getValue("descriptor")).size)

        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("issueclient").createDirectories().resolve("Client.lym")
        val source = example.resolve("issueclient/Client.lym").readText()
        val compilation = CompilationSession(listOf(logic)).use { session ->
            client.writeText(source)
            val checked = session.check(listOf(client), listOf(clientRoot))
            for (bad in listOf(
                source.replace("Ticket(Nat.Succ(x),true)", "Ticket(Nat.Succ(x),false)"),
                source.replace("if (second) { throw other }", "if (second) { c.value = Nat.Succ(c.value); throw other }"),
                source.replace("return verify(c,work,n)", "return verify(c,work,0)"),
            )) {
                client.writeText(bad)
                assertFailsWith<IllegalArgumentException>(bad) { session.check(listOf(client), listOf(clientRoot)) }
            }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("issueclient.sample"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[(42, 12), (1, 11), (2, 12)]", runtime.display()) }
    }

    @Test fun anAbstractStateProtocolAndItsLemmaAreStaticWhileEachCallChoosesItsIndex() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("protocols").createDirectories().resolve("Protocol.lym")
        Files.copy(testResource("fixtures/program-contracts/surface/IndexedProtocol.lym"), provider)
        val (logic, library, functions) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("contracts.jar"),
            listOf("protocols.apply", "protocols.relay")) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(provider)
        val abi = LibrarySnapshot.read(library).exports.getValue(functions["protocols.relay"])
        assertEquals(5, Type.getArgumentTypes(abi.getValue("descriptor")).size)

        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        val source = """
            package use
            import protocols.*
            import lym.core.*
            import lym.program.semantics.*
            public ghost fun counted(): Protocol<Nat,Nat> #transparent =
                StateContract<unary<Nat,Nat>(),Nat,RuntimeException>({ _ -> True },
                    { x,before,y,after -> (after == Nat.Succ(before)) ∧ (y == Nat.Succ(x)) },{ _,_,_,_ -> False })
            public theorem admitted(): (x: Nat) -> counted().accepts(x) by proof {
                @intro(x) @exact(True.intro)
            }
            public fun run(c: Counter, n: Nat): Nat #throws RuntimeException
                #ensures { c.value == Nat.Succ(old(c.value)) } #ensures { result == Nat.Succ(n) }
                #ensures throws { False } {
                return relay<Nat,n,Nat,counted(),admitted(),Bool>(c,{ x -> c.value = Nat.Succ(c.value); Nat.Succ(x) },n,n,true)
            }
            public fun entry(n: Nat): List<Nat> #nothrow {
                val c = Counter(10)
                val m = try { run(c,n) } catch { case caught: RuntimeException => 99 }
                return [m,c.value]
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { session ->
            client.writeText(source)
            val module = session.check(listOf(client), listOf(clientRoot))
            for (bad in listOf(
                source.replace("},n,n,true)", "},n,0,true)"),
                source.replace("c.value = Nat.Succ(c.value)", "c.value = c.value"),
                source.replace("; Nat.Succ(x)", "; x"),
                source.replace("counted(),admitted()", "counted(),True.intro"),
            )) {
                client.writeText(bad)
                assertFailsWith<IllegalArgumentException>(bad) { session.check(listOf(client), listOf(clientRoot)) }
            }
            module
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[42, 11]", runtime.display(41)) }
    }

    @Test fun aPublishedStateProtocolKeepsTheOriginalFailureAndBothWrites() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Counter.lym")
        provider.writeText("""
            package cells
            import lym.core.*
            import lym.program.computation.Signature
            import lym.program.semantics.*
            public class Counter(var value: Nat)
            public ghost fun sig(): Signature.{0} #transparent = Signature.{0}(Bool,{ _ -> Nat })
            public ghost fun counted(issue: RuntimeException): StateContract<sig(),Nat,RuntimeException> #transparent =
                StateContract<sig(),Nat,RuntimeException>(
                    { _ -> True },
                    { _,before,_,after -> after == Nat.Succ(before) },
                    { stop,before,e,after -> if (stop) ((e == issue) ∧ (after == Nat.Succ(before))) else False })
            public fun attempt(c: Counter, issue: RuntimeException, f: fun(stop: Bool): Nat #throws RuntimeException
                #satisfies(counted(issue), state = c.value)
            ): Pair<Nat,Bool> #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } {
                var first: Nat = 0
                return try {
                    first = f(false);
                    (f(true),false)
                } catch { case caught: RuntimeException => (first,sameRef(caught,issue)) }
            }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("cells.jar"), listOf("cells.attempt"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        val source = """
            package use
            import cells.*
            import lym.core.*
            public fun entry(n: Nat): Pair<Pair<Nat,Bool>,Nat> #nothrow {
                val count = Counter(10)
                val alias = count
                val issue = RuntimeException("stop")
                val result = attempt(count, issue, { stop -> {
                    count.value = Nat.Succ(count.value)
                    if (stop) { throw issue }
                    n
                } })
                return (result,alias.value)
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { session ->
            client.writeText(source)
            val module = session.check(listOf(client), listOf(clientRoot))
            for (bad in listOf(
                source.replace("throw issue", "throw RuntimeException(\"stop\")"),
                source.replace("if (stop)", "if (true)"),
                source.replace("count.value = Nat.Succ(count.value)", ""),
            )) {
                client.writeText(bad)
                val failure = assertFailsWith<IllegalArgumentException> { session.check(listOf(client), listOf(clientRoot)) }
                assertContains(failure.message.orEmpty(), "could not establish #ensures")
            }
            module
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("((17, true), 12)", runtime.display(17)) }
    }

    @Test fun directAndBoundCallsUseTheSameCompositeArgumentAcrossTheLibraryBoundary() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("worker").createDirectories().resolve("Pass.lym")
        provider.writeText("""
            package worker
            public fun pass<A: Type>(item: A): A #terminating #nothrow #ensures { result == item } = item
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("worker.jar"),
            listOf("worker.pass"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Use.lym")
        val source = """
            package use
            import lym.core.*
            import worker.*
            public fun forward<B: Type>(value: B): Option<B> #terminating #nothrow
                #ensures { result == Option.some<B>(value) } = pass<Option<B>>(Option.some<B>(value))
            public fun bind<B: Type>(value: B): Option<B> #nothrow #ensures {result == Option.some<B>(value)} {
                val handler: fun(item: Option<B>): Option<B> #nothrow #ensures { result == item } = pass<Option<B>>
                return handler(Option.some<B>(value))
            }
            public fun entry(): Nat #nothrow {
                val a = forward<Nat>(37)
                val b = bind<Bool>(true)
                return when (a) {
                    case Option.none => 0
                    case Option.some(n) => when (b) {
                        case Option.none => 1
                        case Option.some(flag) => if (flag) n else 2
                    }
                }
            }
        """.trimIndent()
        client.writeText(source)
        val compilation = CompilationSession(listOf(logic)).use { session ->
            val compiled = session.check(listOf(client), listOf(clientRoot))
            client.writeText(source.replace("pass<Option<B>>(Option.some<B>(value))", "pass<Option<B>>(Option.none<B>)"))
            val failure = assertFailsWith<IllegalArgumentException> { session.check(listOf(client), listOf(clientRoot)) }
            assertContains(failure.message.orEmpty(), "could not establish #ensures")
            compiled
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("use.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("37", it.display()) }
    }

    @Test fun callbackNonescapeProtectsAnOperandOrACaptureWithoutChangingRuntimeArguments() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Visit.lym")
        provider.writeText("""
            package cells
            public class Cell(var n: Nat)
            public type Step = fun(target: Cell): Unit #nothrow #noescape(target)
            public fun send(c: Cell, act: Step): Nat #nothrow #noescape(c) {
                act(c)
                return c.n
            }
            public fun run(c: Cell, f: fun(): Unit #nothrow #noescape(c)): Nat #nothrow #noescape(c) {
                f()
                return c.n
            }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("cells.jar"),
            listOf("cells.send", "cells.run"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Use.lym")
        client.writeText("""
            package use
            import lym.core.*
            import cells.*
            public fun advance(c: Cell): List<Nat> #nothrow #noescape(c) {
                val alias = c
                val step: Step = { target -> { target.n = Nat.Succ(target.n) } }
                val a = send(alias,step)
                val inc: fun(): Unit #nothrow #noescape(c) = { -> { c.n = Nat.Succ(c.n) } }
                val b = run(c,inc)
                return [a,b,alias.n]
            }
            public fun entry(): List<Nat> #nothrow = advance(Cell(5))
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("use.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("[6, 7, 7]", it.display()) }
    }

    @Test fun anInvocationAndItsExceptionalWriteSurviveAnIndependentLink() {
        val example = testResource("examples/program-contracts/composition")
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("actions").createDirectories().resolve("Once.lym")
        val code = example.resolve("actions/Once.lym").readText()
        CompilationSession().use { compiler ->
            for (bad in listOf(
                code.replace("= f(stop)", "= 0"),
                code.replace("= f(stop)", "{ f(false); return f(stop) }"),
                code.replace("= f(stop)", "= f(false)"),
                code.replace("return invoke()", "invoke(); return invoke()"),
            )) {
                provider.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(provider), listOf(providerRoot)) }
                assertContains(failure.message.orEmpty(), "#ensures")
            }
        }
        provider.writeText(code)
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("actions.jar"),
            listOf("actions.once", "actions.counted")) { targets ->
            assertTrue(targets.trustedAxioms.isEmpty())
            val entries = targets.programs.values.filterIsInstance<CheckedExecutable.Effect>()
            assertEquals(2, entries.size)
            for (action in entries) {
                val steps = effectTerminators(action.entry.sir.blocks).toList()
                assertEquals(1, steps.count { it is SirEffectTerminator.InvokeCallback })
                assertTrue(steps.none { it is SirEffectTerminator.Loop || it is SirEffectTerminator.FieldRequest })
            }
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("consumer").createDirectories().resolve("Once.lym")
        val source = example.resolve("consumer/Once.lym").readText()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            client.writeText(source.replace("if (halt) { throw issue }", "if (halt) { throw RuntimeException(\"other\") }"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(failure.message.orEmpty(), "#ensures")
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("consumer.main"))
        val verified = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(verified, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[[6, 6, 7, 7], [1, 6, 7, 7]]", it.display()) }
    }

    @Test fun checkedCallbackPostsDoNotReplayCapturedEffects() {
        val file = root.resolve("post").createDirectories().resolve("Entry.lym")
        file.writeText("""
            package post
            import lym.core.*
            public class Count(var value: Nat)
            private type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }
            private fun twice(f: Keep, n: Nat): Nat #nothrow #ensures { result == n } = f(f(n))
            public fun entry(n: Nat): List<Nat> #nothrow {
                val count = Count(0)
                val f: Keep = { x -> { count.value = Nat.Succ(count.value); x } }
                return [twice(f, n), count.value]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("post.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("post.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[17, 2]", runtime.display(17)) }
    }

    @Test fun positiveReplyEntersTheNextCheckedInvocationOnlyOnce() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("positive").createDirectories().resolve("Library.lym")
        provider.writeText("""
            package positive
            import lym.core.*
            import lym.math.nat.order.*
            public type Positive = fun(x: Nat): Nat #nothrow
                #requires static { valid: Lt<0,x> } #ensures { Lt<0,result> }
            public fun twice(f: Positive, x: Nat): Nat #nothrow
                #requires static { start: Lt<0,x> } #ensures { Lt<0,result> } = f(f(x) using (valid = start))
            public class Counter(var calls: Nat) {
                public fun step(n: Nat): Nat #nothrow #requires static { Lt<0,n> }
                    #ensures { Lt<0,result> } #ensures { this.calls == Nat.Succ(old(this.calls)) } {
                    this.calls = Nat.Succ(this.calls)
                    return Nat.Succ(n)
                }
            }
            public fun walk(c: Counter)(x: Nat): Nat #nothrow #requires static { Lt<0,x> }
                #ensures { Lt<0,result> } #ensures { c.calls == Nat.Succ(old(c.calls)) } = c.step(x)
            public fun counted(c: Counter, f: fun(x: Nat): Nat #nothrow
                #requires static { valid: Lt<0,x> }
                #ensures { Lt<0,result> } #ensures { c.calls == Nat.Succ(old(c.calls)) }, x: Nat): Nat #nothrow
                #requires static { start: Lt<0,x> }
                #ensures { Lt<0,result> } #ensures { c.calls == Nat.Succ(Nat.Succ(old(c.calls))) } = f(f(x))
            public fun saved(f: Positive, x: Nat): Nat #nothrow
                #requires static { start: Lt<0,x> } #ensures { Lt<0,result> } {
                val y = f(x)
                return f(y)
            }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("positive.jar"),
            listOf("positive.twice", "positive.saved", "positive.counted", "positive.walk", "positive.Counter.step"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        client.writeText("""
            package use
            import lym.core.*
            import lym.math.nat.order.*
            import positive.*
            private fun apply(c: Counter): Nat #nothrow #ensures { c.calls == Nat.Succ(Nat.Succ(old(c.calls))) } =
                counted(c, { x -> { c.calls = Nat.Succ(c.calls); Nat.Succ(x) } }, 1)
            private fun paired(c: Counter): Nat #nothrow #ensures { c.calls == Nat.Succ(Nat.Succ(old(c.calls))) } =
                counted(c,c.step,2)
            private fun grouped(c: Counter): Nat #nothrow #ensures { c.calls == Nat.Succ(Nat.Succ(old(c.calls))) } =
                counted(c,walk(c),3)
            public fun entry(): List<Nat> #nothrow {
                val count = Counter(0)
                val f: Positive = { x -> { count.calls = Nat.Succ(count.calls); Nat.Succ(x) } }
                val invoke = count.step
                return [twice(f,1), count.calls, saved(f,4), count.calls, apply(count), count.calls,
                    paired(count), count.calls, grouped(count), count.calls, invoke(invoke(4)), count.calls]
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[3, 2, 6, 4, 3, 6, 4, 8, 5, 10, 6, 12]", runtime.display()) }
    }

    @Test fun aDependentMethodRetainsItsEvaluatedReceiverAndTheFactsOfBothInvocations() {
        val file = root.resolve("bound").createDirectories().resolve("Proof.lym")
        val source = """
            package bound
            import lym.core.*
            public type Keep = fun(x: Nat): Nat #nothrow #requires static { x == x } #ensures { result == x }
            public class Count(var calls: Nat) {
                public fun touch(n: Nat): Nat #nothrow #requires static { n == n }
                    #ensures { result == n } {
                    this.calls = Nat.Succ(this.calls)
                    return n
                }
            }
            public fun fixed(c: Count,x: Nat): Nat #nothrow #ensures { result == x } {
                val step = c.touch
                return step(step(x))
            }
            public fun hand(c: Count,x: Nat): Nat #nothrow #ensures { result == x } {
                val step: Keep = c.touch
                return step(step(x))
            }
            public fun generic<A: Type>(a: A): A #nothrow #requires static { a == a } #ensures { result == a } = a
            public fun forward<A: Type>(a: A): A #nothrow #ensures {result == a} = generic(generic(a))
            private fun select(c: Count): Count #nothrow {
                c.calls = Nat.Succ(c.calls)
                return c
            }
            public fun entry(): List<Nat> #nothrow {
                val first = Count(0)
                val second = Count(0)
                var receiver = first
                val selected = select(receiver).touch
                receiver = second
                return [selected(selected(41)), first.calls, receiver.calls, fixed(first, 9), first.calls, hand(second, 7), receiver.calls, forward(6)]
            }
        """.trimIndent()
        file.writeText(source)
        val compilation = CompilationSession().use { session ->
            val compiled = session.check(listOf(file), listOf(root))
            file.writeText(source.replace("forward<A: Type>(a: A)", "forward<A: Type>(a: A, b: A)")
                .replace("generic(generic(a))", "generic(generic(b))").replace("forward(6)", "forward(6,7)"))
            val failure = assertFailsWith<IllegalArgumentException> { session.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "could not establish #ensures")
            compiled
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("bound.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("bound.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("[41, 3, 0, 9, 5, 7, 2, 6]", it.display()) }
    }

    @Test fun callbackDecisionsReadOnlyTheReachedFieldsAtEachCallAcrossLibraries() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Guards.lym")
        provider.writeText("""
            package cells
            import lym.core.*
            public class Slot(private var current: Nat) {
                public ghost val value: Nat = this.current
                public fun take(): Nat #nothrow #requires { this.value == 0 } {
                    this.current = 1
                    return this.current
                }
            }
            public class Denied(var code: Nat): RuntimeException("denied")
            public type Open = fun(s: Slot): Nat #nothrow #requires { s.value == 0 } else throw Denied(29)
            public class Cell(var n: Nat, var other: Nat)
            public class Failed(var code: Nat): RuntimeException("guard")
            public type Start = fun(c: Cell): Nat #nothrow #terminating #reads {c} #modifies {c.n}
                #requires { active: c.n == 0 } else throw Failed(41)
                #requires { other: c.other == 0 } else throw Failed(42)
                #ensures { c.n == Nat.Succ(old(c.n)) }
            public fun apply(c: Cell, op: Start): Nat #nothrow =
                try { op(c) } catch { case caught: Failed => caught.code }
            public fun pre(c: Cell, op: Start): Nat #terminating #nothrow #reads {c} #modifies {c.n}
                #requires static { c.n == 0 } #requires static { c.other == 0 }
                #ensures { c.n == Nat.Succ(old(c.n)) } = op(c)
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("cells.jar"),
            listOf("cells.apply", "cells.pre", "cells.Slot.take"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        client.writeText("""
            package use
            import lym.core.*
            import cells.*
            public fun use(s: Slot, read: Open): Nat #nothrow =
                try { read(s) } catch { case caught: Denied => caught.code }
            public fun entry(): List<Nat> #nothrow {
                val read: Open = { s -> s.take() }
                val slot = Slot(0)
                val c = Cell(0,0)
                val alias = c
                val f: Start = { x -> { x.n = Nat.Succ(x.n); x.n } }
                val a = apply(c,f)
                alias.other = 9
                val b = apply(c,f)
                val after = c.n
                alias.n = 0
                val d = apply(c,f)
                return [a,b,after,d,c.n,use(slot,read),use(slot,read)]
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("use.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("[1, 41, 1, 42, 0, 1, 29]", it.display()) }
    }

    @Test fun publishedEffectsSelectTheSameAccessBoundsWithoutRuntimeArguments() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("bounds").createDirectories().resolve("Library.lym")
        Files.copy(testResource("fixtures/program-contracts/surface/EffectBounds.lym"), provider)
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("bounds.jar"),
            listOf("bounds.transferCell", "bounds.apply", "bounds.same", "bounds.nothing", "bounds.observe", "bounds.raise"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        val source = """
            package use
            import lym.core.*
            import bounds.*
            public fun forward(c: Cell, op: Put): Nat #nothrow #terminating
                #effects(transfer([c.left],[c.right])) = op(c)
            public fun entry(x: Nat): List<Nat> #nothrow {
                val c = Cell(x,1)
                val put: Put = transferCell
                val a = apply(c,put)
                val b = c.right
                val stop = try { raise(c) } catch {
                    case caught: Failed => caught.code
                    case other: RuntimeException => 99
                }
                val observed = observe(c,{ v -> v.right })
                val out = forward(c,same)
                return [a,b,stop,observed,out,c.right,nothing(x)]
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { session ->
            client.writeText(source)
            val checked = session.check(listOf(client), listOf(clientRoot))
            // The public exception bound also permits other RuntimeExceptions.
            client.writeText(source.replace("case other: RuntimeException => 99", ""))
            val failure = assertFailsWith<lymc.elab.LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }
            assertContains(failure.message.orEmpty(), "every allowed exit of 'bounds.raise")
            for (bad in listOf(
                source.replace("[c.right]", "[c.left]"),
                source.replace("{ v -> v.right }", "{ v -> { v.left = 0; v.right } }"),
                source.replace("val put: Put = transferCell", "val put: Put = { v -> { v.left = 0; v.left } }"),
            )) {
                client.writeText(bad)
                assertFailsWith<lymc.elab.LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }
            }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[23, 23, 17, 5, 23, 23, 23]", runtime.display(23)) }
    }

    @Test fun publishedEntryFragmentsKeepTheOrderAndTheFailureOfTheSelectedView() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("guards").createDirectories().resolve("Library.lym")
        Files.copy(testResource("fixtures/program-contracts/surface/EntryFragments.lym"), provider)
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("guards.jar"),
            listOf("guards.guarded", "guards.same", "guards.run", "guards.known", "guards.tick", "guards.apply"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        client.writeText("""
            package use
            import lym.core.*
            import guards.*
            public class Count(var calls: Nat)
            private fun bump(c: Count): Nat #nothrow {
                c.calls = Nat.Succ(c.calls)
                return c.calls
            }
            private fun direct(x: Nat, y: Nat): Nat #nothrow =
                try { guarded(x,y) } catch { case caught: Failed => caught.code }
            private fun manual(x: Nat, y: Nat): Nat #nothrow =
                try { same(x,y) } catch { case caught: Failed => caught.code }
            private fun reversed(x: Nat, y: Nat): Nat #nothrow
                #rightZero() as second else throw Failed(y)
                #leftZero() as first else throw Failed(41) = 8
            public fun entry(n: Nat): List<Nat> #nothrow {
                val count = Count(0)
                val f: Guarded = { x, y -> bump(count) }
                val a = try { guarded(bump(count),bump(count)) } catch { case caught: Failed => caught.code }
                val b = try { reversed(n,n) } catch { case caught: Failed => caught.code }
                val c = Counter(0)
                val alias = c
                val op: Tick = tick
                val d = apply(c, op)
                val e = apply(alias, op)
                val g = try { tick(c) } catch { case caught: Failed => caught.code }
                return [a,count.calls,b,d,e,g,c.value,direct(n,n),manual(n,n),direct(0,n),manual(0,n),
                    direct(0,0),manual(0,0),run(f,n,n),run(f,0,n),count.calls,run(f,0,0),known(f),count.calls]
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            // The second tick is rejected by the callback view (42); the direct call uses its own guard (29).
            assertEquals("[41, 2, 17, 1, 42, 29, 1, 41, 41, 17, 17, 8, 8, 41, 17, 2, 3, 4, 4]", runtime.display(17))
        }
    }

    @Test fun publishedCallbackGuardsRunInOrderBeforeBodyEntry() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("guards").createDirectories().resolve("Library.lym")
        provider.writeText("""
            package guards
            import lym.core.*
            public class Failed(var code: Nat): RuntimeException("guard")
            public type Guarded = fun(x: Nat, y: Nat): Nat #nothrow
                #requires { first: x == 0 } else throw Failed(41)
                #requires { second: y == 0 } else throw Failed(y)
            public fun run(f: Guarded, x: Nat, y: Nat): Nat #nothrow =
                try { f(x,y) } catch { case caught: Failed => caught.code }
            public fun known(f: Guarded): Nat #nothrow = f(0,0)
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("guards.jar"),
            listOf("guards.run", "guards.known"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        client.writeText("""
            package use
            import lym.core.*
            import guards.*
            public class Count(var calls: Nat)
            public fun entry(n: Nat): List<Nat> #nothrow {
                val count = Count(0)
                val f: Guarded = { x, y -> { count.calls = Nat.Succ(count.calls); count.calls } }
                return [run(f,n,n), run(f,0,n), count.calls, run(f,0,0), known(f), count.calls]
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[41, 17, 0, 1, 2, 2]", runtime.display(17)) }
    }

    @Test fun publishedIndexBoundUsesTheSelectedSlotOfTheSameArray() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("slots").createDirectories().resolve("Library.lym")
        provider.writeText("""
            package slots
            import lym.collections.array.*
            import lym.core.*
            public type Put = fun(a: MutableArray<Nat,2>, i: Index<2>): Unit #nothrow #reads {} #modifies { a[i] }
            public fun apply(a: MutableArray<Nat,2>, i: Index<2>, put: Put): Unit
                #nothrow #reads {} #modifies { a[i] } = put(a, i)
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("slots.jar"), listOf("slots.apply"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        client.writeText("""
            package use
            import lym.collections.array.*
            import lym.core.*
            import slots.*
            public fun entry(n: Nat): List<Nat> #nothrow {
                val xs = makeMutableArray<Nat>(2,3)
                val alias = xs
                val i = Index<2>(1,True.intro)
                apply(xs, i, { a, k -> a.setIndexed(k,n) })
                return [alias.getIndexed(Index<2>(0,True.intro)), alias.getIndexed(i)]
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[3, 17]", runtime.display(17)) }
    }

    @Test fun terminatingCallbackUsesThePublishedWorkerOnEachInvocation() {
        checkPublishedTwice("#terminating", "#reads {c.value} #modifies {c.value}")
    }

    @Test fun publishedStatefulCallbackPreservesTheClientsAliasAndBothWrites() {
        checkPublishedTwice("", "")
    }

    private fun checkPublishedTwice(completion: String, footprint: String) {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Counter.lym")
        provider.writeText("""
            package cells
            import lym.core.*
            public class Counter(var value: Nat)
            public fun twice(c: Counter, f: fun(x: Nat): Nat #nothrow $completion $footprint
                #ensures { c.value == Nat.Succ(old(c.value)) } #ensures { result == x }, n: Nat): Nat #nothrow $completion $footprint
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } #ensures { result == n } = f(f(n))
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("cells.jar"), listOf("cells.twice"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        client.writeText("""
            package use
            import cells.*
            import lym.core.*
            private fun apply(c: Counter, n: Nat): Nat #nothrow $completion $footprint
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } #ensures { result == n } =
                twice(c, { x -> { c.value = Nat.Succ(c.value); x } }, n)
            public fun entry(n: Nat): List<Nat> #nothrow {
                val count = Counter(10)
                val alias = count
                val result = apply(count,n)
                return [result,alias.value]
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[17, 12]", runtime.display(17)) }
    }

    @Test fun publishedCallbackRethrowsTheOriginalFailureWithBothWritesVisible() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Counter.lym")
        provider.writeText("""
            package cells
            import lym.core.*
            public class Counter(var value: Nat)
            public fun attempt(c: Counter, issue: RuntimeException, f: fun(stop: Bool): Nat #throws RuntimeException
                #ensures { c.value == Nat.Succ(old(c.value)) }
                #ensures throws { if (stop) ((error == issue) ∧ (c.value == Nat.Succ(old(c.value)))) else False }
            ): Pair<Nat,Bool> #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } {
                var first: Nat = 0
                return try {
                    first = f(false);
                    (f(true),false)
                } catch { case caught: RuntimeException => (first,sameRef(caught,issue)) }
            }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("cells.jar"), listOf("cells.attempt"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        client.writeText("""
            package use
            import cells.*
            import lym.core.*
            public fun entry(n: Nat): Pair<Pair<Nat,Bool>,Nat> #nothrow {
                val count = Counter(10)
                val alias = count
                val issue = RuntimeException("stop")
                val result = attempt(count, issue, { stop -> {
                    count.value = Nat.Succ(count.value)
                    if (stop) { throw issue }
                    n
                } })
                return (result,alias.value)
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("((17, true), 12)", runtime.display(17)) }
    }

    @Test fun staticCallbackEvidencePreservesTheResultIndexAndRuntimePayload() {
        val file = root.resolve("indexedcallback").createDirectories().resolve("Entry.lym")
        file.writeText("""
            package indexedcallback
            import lym.core.*
            private inductive class Box<k: Nat>(value: Nat): Type
            private type Wrap = fun(payload: Nat, index: Nat, mirror: Nat): Box<index>
                #nothrow #requires static { valid: index == mirror }
                #requires static { stable: valid == valid }
            private fun pack(value: Nat, n: Nat, m: Nat): Box<n> #nothrow
                #requires static { agree: n == m } #requires static { ok: agree == agree } = Box<n>(value)
            private fun apply(f: Wrap, n: Nat, value: Nat): Box<n> #nothrow = f(value, n, n)
            public fun entry(n: Nat): Nat #nothrow {
                val wrap: Wrap = pack
                val box = apply(wrap, n, Nat.Succ(n))
                return box.value
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("indexedcallback.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("indexedcallback.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("10", runtime.display(9)) }
    }

    @Test fun staticEvidenceIsErasedFromCapturedCallbackArguments() {
        val file = root.resolve("verified").createDirectories().resolve("Entry.lym")
        file.writeText("""
            package verified
            public type Action = fun(n: Nat): Nat #nothrow #requires static { n == 0 }
            private fun keep(value: Nat)(later: Nat): Nat #nothrow #requires static { later == 0 } = value
            private fun make(value: Nat): Action #nothrow = keep(value)
            private fun apply(f: Action): Nat #nothrow = f(0)
            public fun entry(): Nat #nothrow {
                val saved = make(37)
                return apply(saved)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("verified.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("verified.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("37", runtime.display()) }
    }

    @Test fun explicitGuardedCallbacksKeepTheCheckedExceptionBoundAndReceiverIdentity() {
        val source = root.resolve("narrow").createDirectories().resolve("Use.lym")
        source.writeText("""
            package narrow
            import lym.core.*
            private class Missing(): Exception("missing")
            private type Action = fun(Nat, Bool): Nat #throws Missing
            private class Cell(var value: Nat, var calls: Nat) {
                public fun read(n: Nat, fail: Bool): Nat #throws Missing
                    #requires { this.value == n } {
                    this.calls = Nat.Succ(this.calls)
                    if (fail) { throw Missing() }
                    return this.value
                }
            }
            private fun choose(cell: Cell)(n: Nat, fail: Bool): Nat #throws Missing
                #requires { cell.value == n } {
                cell.calls = Nat.Succ(cell.calls)
                if (fail) { throw Missing() }
                return cell.value
            }
            private fun bind(cell: Cell): Action #nothrow = { n, fail -> choose(cell)(n, fail) }
            private fun receiver(cell: Cell): Cell #nothrow {
                cell.calls = Nat.Succ(cell.calls)
                return cell
            }
            private fun method(cell: Cell): Action #nothrow {
                val owner = receiver(cell)
                return { n, fail -> owner.read(n, fail) }
            }
            private fun savedMethod(cell: Cell): Action #nothrow {
                val owner = receiver(cell)
                val saved: Action = { n, fail -> owner.read(n, fail) }
                return saved
            }
            private fun run(f: Action, n: Nat, fail: Bool): Nat =
                try { f(n, fail) } catch {
                    case caught: Missing => 81
                    case other: RuntimeException => 91
                    case unexpected: Exception => 101
                }
            public fun entry(): List<Nat> {
                val cell = Cell(1, 0)
                val f = bind(cell)
                val g = method(cell)
                val h = savedMethod(cell)
                val first = run(f, 1, false)
                val second = run(g, 1, true)
                val savedFirst = run(h, 1, false)
                cell.value = 2
                val third = run(f, 1, true)
                val fourth = run(g, 1, true)
                val fifth = run(f, 2, true)
                val sixth = run(g, 2, false)
                val savedSecond = run(h, 1, true)
                val savedThird = run(h, 2, true)
                return [first, second, third, fourth, fifth, sixth, savedFirst, savedSecond, savedThird, cell.calls]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("narrow.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("narrow.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[1, 81, 91, 91, 81, 2, 1, 91, 81, 8]", runtime.display()) }
    }

    @Test fun callbackChecksTheCurrentHeapBeforeEveryFinalApplication() {
        val source = root.resolve("guarded").createDirectories().resolve("Use.lym")
        source.writeText("""
            package guarded
            import lym.core.*
            private class Missing(): Exception("missing")
            private class Cell(var value: Nat, var calls: Nat)
            private type Action = fun(Nat, Bool): Nat #throws Exception
            private fun read(cell: Cell)(expected: Nat, fail: Bool): Nat #throws Missing
                #requires { cell.value == expected } {
                cell.calls = Nat.Succ(cell.calls)
                if (fail) { throw Missing() }
                return cell.value
            }
            private fun bind(cell: Cell): Action #nothrow = { n, fail -> read(cell)(n, fail) }
            private fun run(f: Action, n: Nat, fail: Bool): Nat =
                try { f(n, fail) } catch {
                    case caught: Missing => 81
                    case other: RuntimeException => 91
                    case unexpected: Exception => 101
                }
            public fun entry(): List<Nat> {
                val cell = Cell(1, 0)
                val alias = cell
                val f = bind(cell)
                val before = cell.calls
                val a = run(f, 1, false)
                alias.value = 2
                val b = run(f, 1, true)
                val c = run(f, 2, true)
                val d = run(f, 2, false)
                return [before, a, b, c, d, cell.calls]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("guarded.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("guards.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[0, 1, 91, 81, 2, 3]", runtime.display()) }
    }

    @Test fun callbackUsesTheOriginalCaptureOnEveryInvocation() {
        val source = root.resolve("callbacks").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package callbacks
            import lym.core.*
            private type Action = fun(Nat): Nat #nothrow
            private class Counter(var count: Nat)
            private fun tick(c: Counter): Nat #nothrow {
                c.count = Nat.Succ(c.count)
                return c.count
            }
            private fun first(a: Nat)(b: Nat): Nat #nothrow #ensures { result == a } = a
            private fun same(a: Nat, b: Nat)(later: Nat): Nat #nothrow #requires static { a == b } = a
            private fun make(x: Nat): Action #nothrow = first(x)
            private fun use(f: Action, x: Nat): Nat #nothrow = f(x)
            public fun entry(): List<Nat> #nothrow {
                val counter = Counter(0)
                val partial = first(tick(counter))
                val a = use(partial, 3)
                val b = use(partial, 4)
                val c = use(first(tick(counter)), 5)
                val f = make(tick(counter))
                val d = use(same(c, c), 7)
                return [a, b, c, f(6), d, counter.count]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("callbacks.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("callbacks.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[1, 1, 2, 3, 2, 3]", runtime.display()) }
    }

    @Test fun forwardingAUnitCallbackConsumesItsPayloadAndPreservesFailures() {
        val source = root.resolve("forward").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package forward
            import lym.core.*
            public class Count(var n: Nat)
            private fun each(f: fun(Bool): Unit #throws Exception): Unit #throws Exception {
                f(false)
                f(true)
            }
            public fun entry(): List<Nat> #nothrow {
                val c = Count(0)
                val issue = RuntimeException("stop")
                val caught: Nat = try {
                    each({ stop -> {
                        c.n = Nat.Succ(c.n)
                        if (stop) { throw issue }
                    } })
                    0
                } catch { case err: Exception => if (sameRef(err,issue)) 1 else 2 }
                return [caught,c.n]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("forward.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("forward.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[1, 2]", runtime.display()) }
    }

    @Test fun exceptionalCallbackRaisesOnlyOnApplication() {
        val source = root.resolve("exceptional").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package exceptional
            import lym.core.*
            private class Missing(): Exception("missing")
            private type Action = fun(Bool): Nat #throws Missing
            private fun choose(a: Nat)(fail: Bool): Nat #throws Missing #requires static { a == a } {
                if (fail) { throw Missing() }
                return a
            }
            public fun entry(): List<Nat> {
                val f: Action = choose(7)
                val first = try { f(false) } catch { case caught: Missing => 81 case other: Exception => 91 }
                val second = try { f(true) } catch { case caught: Missing => 82 case other: Exception => 92 }
                return [first, second]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("exceptional.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("exceptional.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[7, 82]", runtime.display()) }
    }

    @Test fun captureRunsOnceAndOnlyTheLastGroupCanThrow() {
        val source = root.resolve("groups").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package groups
            import lym.core.*
            private class Counter(var count: Nat)
            private class Missing(): Exception("missing")
            private fun tick(c: Counter): Nat #nothrow {
                c.count = Nat.Succ(c.count)
                return c.count
            }
            private fun pick(a: Nat)(b: Nat)(c: Nat): Nat #requires { a == c } = b
            private fun checked(a: Nat)(flag: Bool): Nat #throws Missing #requires static { a == a } {
                if (flag) { throw Missing() }
                return a
            }
            public fun entry(): List<Nat> {
                val counter = Counter(0)
                val select = pick(tick(counter))(tick(counter))
                val before = counter.count
                val accepted = try { select(1) } catch { case caught: RuntimeException => 97 }
                val rejected = try { select(tick(counter)) } catch { case caught: RuntimeException => 99 }
                val again = try { select(1) } catch { case caught: RuntimeException => 98 }
                val checkFlag = checked(tick(counter))
                val raised = try { checkFlag(true) } catch { case caught: Missing => 96 }
                val direct = try { checked(tick(counter))(false) } catch { case caught: Missing => 95 }
                return [before, accepted, rejected, again, raised, direct, counter.count]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("groups.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("effect-groups.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("[2, 2, 99, 2, 96, 5, 5]", runtime.display())
        }
    }
}
