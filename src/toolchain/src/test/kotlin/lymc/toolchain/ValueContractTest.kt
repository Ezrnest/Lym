package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class ValueContractTest {
    @TempDir lateinit var root: Path

    @Test fun twiceUsesThePublicContractOfTheActualFunction() {
        val provider = root.resolve("transforms").createDirectories().resolve("Proof.lymx")
        provider.writeText("""
            package transforms
            import lym.core.*
            import lym.logic.And
            import lym.math.nat.order.*
            import lym.program.computation.Signature
            import lym.program.semantics.*

            public ghost fun unary(): Signature.{0} #transparent = Signature.{0}(Nat,{ _: Nat -> Nat })
            public ghost fun positive(): ValueContract<unary()> #transparent =
                ValueContract<unary()>({ x -> Lt<0,x> },{ _,y -> Lt<0,y> })
            public fun twice(f: Nat -> Nat,n: Nat): Nat #transparent = f(f(n))
            public theorem twicePositive(f: Nat -> Nat,law: ValueSatisfies<unary(),f,positive()>,n: Nat,h: Lt<0,n>):
                Lt<0,twice(f,n)> by proof {
                @exact(composeValueContracts<Nat,Nat,Nat>(f,f,positive(),positive(),positive().guarantees,
                    law,law,{ _,_,_,known -> known },{ _,_,_,_,_,last -> last })(n,h))
            }

            public fun advance(x: Nat): Nat = Nat.Succ(x)
            private ghost fun exactStep(): ValueContract<unary()> #transparent =
                ValueContract<unary()>({ _ -> True },bothResults<unary()>(
                    { _,y -> Lt<0,y> },{ x,y -> y == Nat.Succ(x) }))
            private theorem advanceLaw(): ValueSatisfies<unary(),advance,exactStep()> by proof {
                @intro(x) @intro(h)
                @exact(And(True.intro,eqRefl(Nat.Succ(x))))
            }
            public theorem asPositive(): ValueSatisfies<unary(),advance,positive()> by proof {
                @exact(refineValueContract<unary()>(advance,exactStep(),positive(),advanceLaw(),
                    { _,_ -> True.intro },{ _,_,_,facts -> facts.left }))
            }
        """.trimIndent())
        val header = root.resolve("transforms.lymi")
        val publication = CompilationSession().use { session ->
            session.publishInterface(listOf(provider), listOf(root), header)
        }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Client.lymx")
        val source = """
            package client
            import transforms.*
            import lym.core.*
            import lym.math.nat.order.*
            import lym.program.semantics.*

            public theorem actual(): Lt<0,twice(advance,1)> by proof {
                @exact(twicePositive(advance,asPositive(),1,True.intro))
            }
            public theorem deployed(owner: String): FnSatisfies.{0,0}<Unit,Unit,pureSpec<Nat,{ _: Nat -> Nat }>,Unit,Unit,
                pureMachine<Nat,{ _: Nat -> Nat }>(owner,advance),Nat,{ _: Nat -> Nat },
                directTarget<Nat,{ _: Nat -> Nat }>(),pureCallContract<unary()>(positive())> by proof {
                @exact(pureCallSatisfies<unary()>(owner,advance,positive(),asPositive()))
            }
            private ghost fun narrow(): ValueContract<unary()> #transparent =
                ValueContract<unary()>({ x -> Lt<10,x> },{ _,y -> Lt<0,y> })
            private ghost fun weak(): ValueContract<unary()> #transparent =
                ValueContract<unary()>({ x -> Lt<0,x> },{ _,y -> natLe(0,y) })
            public theorem use(f: Nat -> Nat,other: Nat -> Nat,law: ValueSatisfies<unary(),f,positive()>,
                x: Nat,h: Lt<0,x>): Lt<0,twice(f,x)> by proof {
                @exact(twicePositive(f,law,x,h))
            }
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(header, publication.sha256))).use { session ->
            client.writeText(source)
            val checked = session.check(listOf(client), listOf(root))
            for (name in listOf("client.actual", "client.use", "client.deployed")) {
                val theorem = checked.selectExport(name)
                assertTrue(theorem.owner.replayDependencies(theorem.name).axioms.isEmpty())
            }
            for (bad in listOf(
                source.replace("unary(),f,positive()", "unary(),other,positive()"),
                source.replace("unary(),f,positive()", "unary(),f,narrow()"),
                source.replace("unary(),f,positive()", "unary(),f,weak()"),
            )) {
                client.writeText(bad)
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(root)) }
                assertEquals(bad.lines().indexOfFirst { "twicePositive(f,law" in it } + 1, error.span.start.line, error.message)
            }
        }
    }
}
