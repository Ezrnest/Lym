package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import lymc.backend.jvm.application.LibrarySnapshot
import lymc.elab.LogicDiagnostic
import lymc.erasure.lowerToMir
import lymc.testing.testResource
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedMir
import org.jetbrains.org.objectweb.asm.Type
import org.junit.jupiter.api.io.TempDir

class TotalCallbackContractJvmTest {
    @TempDir lateinit var root: Path

    @Test fun composedClosureUsesTheActualIntermediateAndBothIndependentLibraries() {
        val example = testResource("examples/program-contracts/composition")
        fun copy(base: Path, path: String): Path {
            val file = base.resolve(path)
            file.parent.createDirectories()
            return Files.copy(example.resolve(path), file)
        }
        val providers = root.resolve("providers")
        val composition = copy(providers, "composition/Compose.lymx")
        val body = composition.readText()
        CompilationSession().use { session ->
            for (bad in listOf(
                body.replace(" using (ready(x,start,y,left))", ""),
                body.replace("f: Checked", "other: D, f: Checked").replace("\n    z\n}", "\n    other\n}"),
                body.replace("And.intro(left,right)", "And.intro(right,left)"),
            )) {
                composition.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(composition), listOf(providers)) }
            }
        }
        composition.writeText(body)
        val functions = publishJvmFixtureLibrary(composition, providers, root.resolve("compose.jar"),
            listOf("composition.compose")) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(composition)
        val abi = LibrarySnapshot.read(functions.jvm).exports.getValue(functions.functions["composition.compose"])
        assertEquals(2, Type.getArgumentTypes(abi.getValue("descriptor")).size)

        val source = copy(providers, "tickets/Tickets.lymx")
        val tickets = publishJvmFixtureLibrary(source, providers, root.resolve("tickets.jar"),
            listOf("tickets.issue", "tickets.read"), listOf(functions.logic)) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(source)
        val clientRoot = root.resolve("client")
        val client = copy(clientRoot, "ticketclient/Client.lym")
        val compilation = CompilationSession(listOf(functions.logic, tickets.logic)).use { session ->
            val checked = session.check(listOf(client), listOf(clientRoot))
            val valid = client.readText()
            for (bad in listOf(valid.replace("h(n)", "h(0)"), valid.replace("issue,read,", "issue,{ p -> n },"))) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(client), listOf(clientRoot)) }
            }
            checked
        }
        val program = compilation.program("ticketclient.run").prepare()
        val checked = CheckedMir.verifyErasure(program, lowerToMir(program))
        val output = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(functions.jvm, tickets.jvm), compilation.libraryOrigins)
            .compile().writeJar(output)
        withJvmFixture(output) { runtime ->
            assertEquals("1", runtime.display(0))
            assertEquals("42", runtime.display(41))
        }
    }

    @Test fun checkedGroupPacketsDoNotReachThePublishedRuntimeSignature() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("groups").createDirectories().resolve("Library.lymx")
        provider.writeText("""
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
        """.trimIndent())
        val (logic, library, functions) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("groups.jar"),
            listOf("groups.left", "groups.one", "groups.apply"))
        Files.delete(provider)
        val exports = LibrarySnapshot.read(library).exports
        fun arity(name: String) = Type.getArgumentTypes(exports.getValue(functions[name]).getValue("descriptor")).size
        assertEquals(0, arity("groups.one"))
        assertEquals(3, arity("groups.left"))
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Run.lym")
        client.writeText("""
            package use
            import groups.*
            public fun local(i: Nat,b: Bool,j: Nat): Nat #satisfies(first()) = i
            public fun entry(n: Nat): Nat #total #ensures { result == n } = apply(local,apply(left,n))
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val program = compilation.program("use.entry").prepare()
        val checked = CheckedMir.verifyErasure(program, lowerToMir(program))
        val output = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(output)
        withJvmFixture(output) { runtime -> assertEquals("23", runtime.display(23)) }
    }

    @Test fun publishedValueLawCertifiesTheFunctionPassedToTwice() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("steps").createDirectories().resolve("Positive.lymx")
        provider.writeText("""
            package steps
            import lym.core.*
            import lym.math.nat.order.*
            import lym.program.computation.Signature
            import lym.program.semantics.*

            public ghost fun unary(): Signature.{0} #transparent = Signature.{0}(Nat,{ _: Nat -> Nat })
            public ghost fun positive(): ValueContract<unary()> #transparent =
                ValueContract<unary()>({ x -> Lt<0,x> },{ _,y -> Lt<0,y> })
            public fun advance(x: Nat): Nat = Nat.Succ(x)
            public theorem asPositive(): ValueSatisfies<unary(),advance,positive()> by proof {
                @intro(x) @intro(h) @exact(True.intro)
            }
            public type Positive = fun(x: Nat): Nat #satisfies(positive())
            public fun twice(f: Positive, n: Nat): Nat #total
                #requires static { start: Lt<0,n> } #ensures { Lt<0,result> } = f(f(n))
        """.trimIndent())
        val (logic, library, functions) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("steps.jar"),
            listOf("steps.advance", "steps.twice"))
        Files.delete(provider)
        val exported = LibrarySnapshot.read(library).exports
        val twice = exported.getValue(functions["steps.twice"])
        assertEquals(2, Type.getArgumentTypes(twice.getValue("descriptor")).size)

        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        val source = """
            package use
            import steps.*
            import lym.core.*
            import lym.math.nat.order.*
            import lym.program.semantics.*

            private fun applyStep(f: Nat -> Nat, law: ValueSatisfies<unary(),f,positive()>, n: Nat): Nat #total
                #requires static { ready: positive().accepts(n) }
                #ensures { positive().guarantees(n,result) } by proof { @exact(law(n,ready)) } = f(n)
            private fun zero(n: Nat): Nat #total = 0
            public fun entry(n: Nat): Nat #total #ensures { Lt<0,result> } =
                twice({ x -> applyStep(advance,asPositive(),x) },Nat.Succ(n))
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { session ->
            client.writeText(source)
            val checked = session.check(listOf(client), listOf(clientRoot))
            client.writeText(source.replace("applyStep(advance,", "applyStep(zero,"))
            val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }
            assertEquals(source.lines().size, error.span.start.line, error.message)
            checked
        }
        val program = compilation.program("use.entry").prepare()
        val checked = CheckedMir.verifyErasure(program, lowerToMir(program))
        assertEquals(setOf(functions["steps.advance"], functions["steps.twice"]),
            checked.program.functions.filter { it.importedInterface }.mapTo(mutableSetOf()) { it.name })
        val output = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(output)
        withJvmFixture(output) { runtime ->
            assertEquals("3", runtime.display(0))
            assertEquals("42", runtime.display(39))
        }
    }

    @Test fun erasedCallbackEvidenceLeavesBothApplicationsAndTheirActualValues() {
        val source = root.resolve("steps").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package steps
            import lym.core.*
            private type Step = fun(x: Nat): Nat #total
                #requires static { valid: x == 1 } #ensures { result == 1 }
            private fun twice(f: Step, x: Nat): Nat #total
                #requires static { start: x == 1 } #ensures { result == 1 } = f(f(x))
            private fun keep(n: Nat): Nat #total
                #requires static { same: n == 1 } #ensures { result == 1 } by proof { @exact(same) } = n

            private type Increment = fun(x: Nat): Nat #total
                #requires static { valid: x == x } #ensures { result == Nat.Succ(x) }
            private fun advance(f: Increment, x: Nat): Nat #total {
                val next = f
                return next(next(x))
            }
            public fun entry(n: Nat): List<Nat> #total =
                [twice(keep, 1), twice({ x -> x }, 1), advance({ x -> Nat.Succ(x) }, n)]
        """.trimIndent())
        val program = CompilationSession().use { it.check(listOf(source), listOf(root)).program("steps.entry").prepare() }
        val checked = CheckedMir.verifyErasure(program, lowerToMir(program))
        val jar = root.resolve("steps.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("[1, 1, 2]", runtime.display(0))
            assertEquals("[1, 1, 42]", runtime.display(40))
        }
    }
}
