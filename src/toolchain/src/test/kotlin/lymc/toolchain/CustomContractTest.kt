package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.signature.CallableSignature
import lymc.testing.testResource
import org.junit.jupiter.api.io.TempDir

class CustomContractTest {
    @TempDir lateinit var root: Path

    @Test fun namedAdmissionsCheckTheActualInputAndRequireExecutableDecisionOperands() {
        val file = root.resolve("demo").createDirectories().resolve("Contracts.lym")
        val source = """
            package demo
            import lym.core.*
            import lym.program.semantics.*
            public ghost fun exact(expected:Nat):EntryFragment<Nat> #transparent =
                onEntry<Nat>({ x -> x == expected })
            public class Failed(var code: Nat): RuntimeException("guard")
            public fun keep(x: Nat): Nat #nothrow #exact(0) as first else throw Failed(x)
                #ensures { result == 0 } by proof { @exact(first) } = x
            public fun known(): Nat #nothrow = keep(0)
            public fun tryIt(x: Nat): Nat #nothrow =
                try { keep(x) } catch { case caught: Failed => caught.code }
            public fun frozen(n:Nat): Nat #nothrow #exact(0) as static valid
                #requires static { stable: valid == valid } = n
            public fun cold(n:Nat): Nat #nothrow #requires static { ok: n == 0 } =
                frozen(n) using (valid = ok)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root))
            for (bad in listOf(
                source.replace("as first", "as static first"),
                source.replace("as first", "as x"),
                source.replace("valid = ok", "privateName = ok"),
                source.replace("frozen(n) using", "frozen(1) using"),
                source.replace("keep(x: Nat)", "keep(x: Bool)"),
                source.replace("keep(x: Nat)", "keep(x: Nat, ghost limit: Nat)")
                    .replace("#exact(0) as first", "#exact(limit) as first")
                    .replace("keep(0)", "keep(0,0)").replace("keep(x)", "keep(x,0)"),
                source.replace("stable: valid", "valid: valid"),
                source.replace("as static valid", "as static valid by proof { @exact(Eq.refl(n)) }"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun runtimeSourcesOfProjectedArgumentsAgreeWithHandwrittenGuardsAfterReplay() {
        val file = root.resolve("guards").createDirectories().resolve("Guards.lym")
        Files.copy(testResource("fixtures/program-contracts/surface/EntryFragments.lym"), file)
        val snapshot = root.resolve("guards.snapshot")
        CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            Files.delete(file)
            val valid = LogicLibraryInput.localSnapshot(snapshot, digest)
            session.replaceLibraries(listOf(valid))
            val checked = session.checkLibraryFor("guards.directTick")
            val call = assertNotNull(checked.effectExecutionEntry("guards.directTick")).sir
            val module = PublishedLogicLibrary.read(valid).contents.modules.getValue("guards")
            fun signature(name: String): CallableSignature {
                val function = module.functionName("guards.$name")
                val step = module.steps.single { it.candidate.replayName == function }
                return assertIs<DeclarationCandidate.EffectProgram>(step.candidate).sir.arguments.callSignature
            }
            assertEquals(signature("same").requirements, signature("guarded").requirements)
            assertEquals(setOf(module.functionName("guards.tick")), call.staticCalls)
        }
    }

    @Test fun stateProtocolsCheckTheOriginalSelectionEveryApplicationAndTheActualPayload() {
        val file = root.resolve("step").createDirectories().resolve("Contracts.lym")
        val source = """
            package step
            import lym.core.*
            import lym.program.computation.Signature
            import lym.program.semantics.*
            public class Counter(var value: Nat)
            public ghost fun tickSig(): Signature.{0} #transparent = Signature.{0}(Counter,{ _ -> Nat })
            public ghost fun advance(): StateContract<tickSig(),Nat,RuntimeException> #transparent =
                StateContract<tickSig(),Nat,RuntimeException>(
                    { _ -> True },
                    { _,before,y,after -> (after == Nat.Succ(before)) ∧ (y == after) },
                    { _,_,_,_ -> False })
            public fun tick(c: Counter): Nat #nothrow #satisfies(advance(), state = c.value) {
                c.value = Nat.Succ(c.value)
                return c.value
            }
            public type Tick = fun(x: Counter): Nat #satisfies(advance(), state = x.value) #nothrow
            public fun twice(c: Counter, f: Tick): Nat #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } {
                f(c)
                return f(c)
            }
            public fun entry(): Nat #nothrow = twice(Counter(0),tick)
            public ghost fun start(v: Nat): StateContract<tickSig(),Nat,RuntimeException> #transparent =
                StateContract<tickSig(),Nat,RuntimeException>(
                    { _ -> v == 0 },
                    { _,_,_,after -> after == Nat.Succ(v) },
                    { _,_,_,_ -> False })
            public fun enter(c: Counter): Nat #satisfies(start(c.value), state = c.value) #nothrow {
                c.value = Nat.Succ(c.value)
                return c.value
            }
            public fun cold(c: Counter): Nat #nothrow #requires static { c.value == 0 } = enter(c)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val snapshot = root.resolve("step.snapshot")
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            Files.delete(file)
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use {
                val checked = it.checkLibraryFor("step.entry").selectExport("step.entry")
                assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            }
            for (bad in listOf(
                source.replace("return c.value", "return 0"),
                source.replace("c.value = Nat.Succ(c.value)", "c.value = c.value"),
                source.replace("    f(c)\n", ""),
                source.replace("#requires static { c.value == 0 }", "#requires static { c.value == 1 }"),
                source.replace("start(c.value)", "start(1)"),
                source.replace("state = x.value", "state = true"),
                source.replace("state = x.value", "state = result"),
                source.replace("state = x.value", "status = x.value"),
                source.replace("state = x.value)", "state = x.value) #requires static { True }"),
                source.replace("advance(), state = c.value)", "advance(), state = c.value) #satisfies(advance(), state = c.value)"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun methodsCheckBothStateRelationsEvenWhenOneExitIsUnreachable() {
        val file = root.resolve("cells").createDirectories().resolve("Counter.lym")
        val source = """
            package cells
            import lym.core.*
            import lym.program.computation.Signature
            import lym.program.semantics.*
            public class Counter(var value: Nat) {
                public fun keep(stop: Bool): Nat #throws RuntimeException #satisfies(counted(), state = this.value) {
                    this.value = Nat.Succ(this.value)
                    if (stop) { throw RuntimeException("failure") }
                    return 0
                }
            }
            public ghost fun sig(): Signature.{0} #transparent = Signature.{0}(Bool,{ _ -> Nat })
            public ghost fun counted(): StateContract<sig(),Nat,RuntimeException> #transparent =
                StateContract<sig(),Nat,RuntimeException>(
                    { _ -> True },
                    { _,before,_,after -> after == Nat.Succ(before) },
                    { stop,before,e,after -> if (stop) (after == Nat.Succ(before)) else False })

            public class Steady(var value: Nat) {
                public fun always(stop: Bool): Nat #throws RuntimeException #satisfies(counted(), state = this.value) {
                    this.value = Nat.Succ(this.value)
                    return 0
                }
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val checked = session.check(listOf(file), listOf(root)).selectExport("cells.Counter.keep")
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            for (bad in listOf(
                source.replace("if (stop) (after == Nat.Succ(before)) else False", "False"),
                source.replace("if (stop) { throw", "if (true) { throw"),
                source.replace("state = this.value", "state = 0"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun aGroupRetainsItsIndicesIncludingAnEmptyOrDependentTail() {
        val file = root.resolve("groups").createDirectories().resolve("Contracts.lym")
        val source = """
            package groups
            import lym.core.*
            import lym.program.computation.Signature
            import lym.program.semantics.*
            public ghost fun empty(): Signature.{0} #transparent = Signature.{0}(Unit,{ _ -> Nat })
            public ghost fun fixed(): Contract<empty()> #transparent =
                ValueContract<empty()>({ _ -> True }, { _,r -> r == 1 })
            public fun one(): Nat #satisfies(fixed()) = 1
            public ghost fun ternary(): Signature.{0} #transparent = Signature.{0}(
                Sigma<Nat,{ _: Nat -> Sigma<Bool,{ _: Bool -> Nat }> }>,{ _ -> Nat })
            public ghost fun first(): Contract<ternary()> #transparent =
                ValueContract<ternary()>({ v -> v.first == v.second.second }, { v,r -> r == v.first })
            public fun left(x: Nat,y: Bool,z: Nat): Nat #satisfies(first()) = x
            public type Select = fun(i: Nat,flag: Bool,j: Nat): Nat #satisfies(first())
            public fun apply(f: Select,n: Nat): Nat #total #ensures { result == n } = f(n,true,n)
            public inductive class Tag<n: Nat>(value: Nat)
            public ghost fun dependent(): Signature.{0} #transparent = Signature.{0}(
                Sigma<Nat,{ k: Nat -> Tag<k> }>,{ a -> Tag<a.first> })
            public ghost fun keepTag(): ContractFragment<dependent()> #transparent =
                onReturn<dependent()>({ a,y -> y == a.second })
            public fun checkTag(n: Nat,t: Tag<n>): Tag<n> #total #keepTag() = t
            public fun direct(n: Nat): Nat #total #ensures { result == n } = left(apply(left,n),true,n)
            public fun run(): Nat #total #ensures { result == 1 } = apply(left,one())
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val program = session.check(listOf(file), listOf(root)).selectExport("groups.run")
            assertEquals(emptySet(), program.owner.replayDependencies(program.name).axioms)
            for (bad in listOf(
                source.replace("fixed()) = 1", "fixed()) = 2"),
                source.replace("apply(left,n),true,n", "apply(left,0),true,n"),
                source.replace("f(n,true,n)", "f(n,true,0)"),
                source.replace("first()) = x", "first()) = 0"),
                source.replace("t: Tag<n>", "t: Tag<0>").replace("Tag<n> #total", "Tag<0> #total"),
                source.replace("keepTag() = t", "keepTag() = Tag<n>(0)"),
                source.replace("y: Bool,z: Nat", "y: Nat,z: Bool"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun aPublishedFragmentAndProtocolApplyToTheLastGroupAndAliases() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("definitions").createDirectories().resolve("Keep.lymx")
        provider.writeText("""
            package definitions
            import lym.core.*
            import lym.program.computation.Signature
            import lym.program.semantics.*

            public ghost fun endo<A>(): Signature.{0} #transparent = Signature.{0}(A,{ _: A -> A })
            public ghost fun unchanged<A>(): ContractFragment<endo<A>()> #transparent =
                onReturn<endo<A>()>({ x,y -> y == x })
            public ghost fun holds(v: Nat): Contract<endo<Nat>()> #transparent =
                complete<endo<Nat>()>({ x -> x == v },unchanged<Nat>())
            public fun keep(v: Nat)(n: Nat): Nat #satisfies(holds(v)) = n
            public fun choose(first: Nat)(second: Nat)(n: Nat): Nat #satisfies(holds(second)) = n
            public fun twice(v: Nat, f: fun(arg: Nat): Nat #satisfies(holds(v))): Nat
                #ensures { result == v } = f(f(v))
        """.trimIndent())
        val header = root.resolve("definitions.lymi")
        val publication = CompilationSession().use { session ->
            session.publishInterface(listOf(provider), listOf(providerRoot), header)
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        val source = """
            package use
            import definitions.*
            import definitions.unchanged as sameValue
            public fun preserve<A>(a: A): A #total #sameValue<A>() = a
            public fun run(n: Nat): Nat #total #definitions.unchanged<Nat>() = twice(n,keep(n))
            public fun chooseLast(n: Nat): Nat #total #sameValue<Nat>() = twice(n,choose(0)(n))
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(header, publication.sha256))).use { session ->
            client.writeText(source)
            val program = session.check(listOf(client), listOf(clientRoot)).selectExport("use.run")
            assertEquals(emptySet(), program.owner.replayDependencies(program.name).axioms)
            for (bad in listOf(
                source.replace("keep(n)", "keep(0)"),
                source.replace("choose(0)(n)", "choose(n)(0)"),
                source.replace("sameValue<A>", "sameValue<Nat>"),
                source.replace("definitions.unchanged<Nat>", "definitions.unchanged<Bool>"),
                source.replace("twice(n,keep(n))", "twice(0,keep(0))"),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(client), listOf(clientRoot)) }
            }
        }
    }

    @Test fun eachFragmentAndAdditionalGuaranteeMustHold() {
        val file = root.resolve("steps").createDirectories().resolve("Composed.lym")
        val source = """
            package steps
            import lym.core.*
            import lym.program.computation.Signature
            import lym.program.semantics.*

            public ghost fun unary(): Signature.{0} #transparent = Signature.{0}(Nat,{ _: Nat -> Nat })
            public ghost fun at(v: Nat): ContractFragment<unary()> #transparent =
                onReturn<unary()>({ _,y -> y == v })
            public ghost fun fixed(): Contract<unary()> #transparent =
                complete<unary()>({ _ -> True },bothFragments<unary()>(at(2),at(2)))
            public fun grouped(first: Nat)(n: Nat): Nat #total #at(2) #ensures { result == 2 } = 2
            public fun two(n: Nat): Nat #satisfies(fixed()) #at(2)
                #ensures { result == 2 } by proof { @exact(eqRefl(2)) } = 2
            public fun use(f: fun(x: Nat): Nat #total #at(2) #ensures { result == 2 }, n: Nat): Nat
                #total #ensures { result == 2 } = f(n)
            public fun run(n: Nat): Nat #total #at(2) = use(two,n)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("steps.run")
            for (bad in listOf(
                source.replace("at(2),at(2)", "at(1),at(2)"),
                source.replace("at(2),at(2)", "at(2),at(1)"),
                source.replace("fixed()) #at(2)", "fixed()) #at(3)"),
                source.replace("eqRefl(2)", "eqRefl(1)"),
                source.replace("result == 2 } = 2", "result == 1 } = 2"),
                source.replace("#total #at(2) #ensures", "#total #at(3) #ensures"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun applicationsShareAContractAndCannotChangeItsEntryOrResult() {
        val file = root.resolve("steps").createDirectories().resolve("Identity.lym")
        val source = """
            package steps
            import lym.core.*
            import lym.program.computation.Signature
            import lym.program.semantics.*

            public ghost fun unary(): Signature.{0} #transparent = Signature.{0}(Nat,{ _: Nat -> Nat })
            public ghost fun keeps(): ContractFragment<unary()> #transparent =
                onReturn<unary()>({ x,y -> y == x })
            public ghost fun identity(): Contract<unary()> #transparent =
                complete<unary()>({ _ -> True },keeps())
            public fun preserve(n: Nat): Nat #total #keeps() = n
            public fun same(n: Nat): Nat #satisfies(identity()) = n
            public type Keep = fun(item: Nat): Nat #satisfies(identity())
            public fun twice(f: Keep, n: Nat): Nat #total #ensures { result == n } = f(f(n))
            public fun run(x: Nat): Nat #total #ensures { result == x } = twice(same,x)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("steps.run")
            for (bad in listOf(
                source.replace("#keeps() = n", "#keeps() = 0"),
                source.replace("#satisfies(identity()) = n", "#satisfies(identity()) = 0"),
                source.replace("#keeps() = n", "#identity() = n"),
                source.replace("#satisfies(identity()) = n", "#satisfies(keeps()) = n"),
                source.replace("#satisfies(identity()) = n", "#satisfies(identity()) #requires static { n == 0 } = n"),
                source.replace("#satisfies(identity()) = n", "#requires static { n == 0 } #satisfies(identity()) = n"),
                source.replace("#satisfies(identity()) = n", "#satisfies(identity()) #satisfies(identity()) = n"),
                source.replace("twice(same,x)", "twice({ y -> 0 },x)"),
                source.replace("same(n: Nat): Nat", "same(n: Bool): Bool"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }
}
