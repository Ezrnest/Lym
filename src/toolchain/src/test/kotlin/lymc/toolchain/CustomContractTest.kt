package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class CustomContractTest {
    @TempDir lateinit var root: Path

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
