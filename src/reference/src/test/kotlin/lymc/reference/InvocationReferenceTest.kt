package lymc.reference

import java.math.BigInteger
import java.nio.file.Files
import java.nio.file.Path
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.termDependencies
import lymc.toolchain.CompilationSession
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class InvocationReferenceTest {
    @TempDir lateinit var directory: Path

    @Test fun resolvesTheActualCaptureAndCertifiesTheCall() {
        val source = Files.writeString(directory.resolve("Calls.lymx"), """
            package testcalls
            import lym.program.computation.*
            import lym.program.heap.Store
            import lym.program.identity.Fn
            import lym.program.semantics.*

            public ghost fun initial(): Heap.{0}<Unit> #transparent =
                Heap.{0}<Unit>(RefWorld.{0,0}<Unit>([]), emptyAllocationOrigins.{0}(), Store.empty<Type,{ T: Type -> T }>)

            private fun returnsNat(_: Bool): Type #transparent = Nat
            public fun shape(_: Unit): CodeSpec.{0} #transparent =
                CodeSpec.{0}(Nat, { _: Nat -> Signature.{0}(Bool,returnsNat) })
            private ghost fun table(): Registry<Unit,Unit,shape> #transparent =
                Registry<Unit,Unit,shape>([ClosureEntry<Unit,shape>(Unit.unit,9),ClosureEntry<Unit,shape>(Unit.unit,37)])
            private ghost fun worker(key: Unit,env: shape(key).Env,arg: shape(key).sig(env).Arg):
                Computation<Unit,Bool,shape(key).sig(env).Ret(arg)> #transparent =
                Computation.done<Unit,Bool,Nat>(if (arg) env else 0)
            public ghost fun machine(): Machine<Unit,Unit,shape,Bool,Heap.{0}<Unit>> #transparent =
                heapMachine<Unit,Unit,shape,Bool>(table(),worker)

            public fun dispatch(id: Nat): Computation<Unit,Bool,Nat> #transparent =
                Computation.invoke<Unit,Bool,Bool,returnsNat>(Fn<Unit,Bool,returnsNat>(id),true)

            private fun wrongResult(_: Nat): Type #transparent = Nat
            public fun wrongSignature(): Computation<Unit,Bool,Nat> #transparent =
                Computation.invoke<Unit,Bool,Nat,wrongResult>(Fn<Unit,Nat,wrongResult>(0),1)
        """.trimIndent())
        fun name(local: String) = LName("testcalls.$local")
        val module = CompilationSession().use { session ->
            session.check(listOf(source)).modules.single { it.typeOf(name("dispatch")) != null }
        }
        val initial = LymTerm.Const(name("initial"))
        val machine = LymTerm.Const(name("machine"))
        fun dispatch(id: Long) = module.computationOf(name("dispatch"), arguments = listOf(number(id)))
        for ((id, capture) in listOf(0L to 9L, 1L to 37L)) {
            val execution = ComputationReference(dispatch(id), initial, machine)
            val before = execution.heap
            assertEquals(ComputationObservation.Yielded, execution.advance(1))
            assertNull(execution.certificate)
            assertEquals(ComputationObservation.Returned(number(capture)), execution.advance(1))
            assertSame(before, execution.heap)
            val certificate = assertNotNull(execution.certificate)
            assertTrue(certificate.axioms.isEmpty())
            val dependencies = termDependencies(certificate.proposition, certificate.proof)
            assertContains(dependencies, LName("lym.program.semantics.Step.invoke"))
            assertContains(dependencies, LName("lym.program.semantics.prefixCompletion"))
        }

        val missing = ComputationReference(dispatch(2), initial, machine)
        assertContains(assertFailsWith<CoreKernelException> { missing.advance(1) }.message.orEmpty(), "not registered")
        assertNull(missing.certificate)
        val wrong = ComputationReference(module.computationOf(name("wrongSignature")), initial, machine)
        assertContains(assertFailsWith<CoreKernelException> { wrong.advance(1) }.message.orEmpty(), "different signature")
        assertNull(wrong.certificate)
        val withoutMachine = ComputationReference(dispatch(0), initial)
        assertContains(assertFailsWith<CoreKernelException> { withoutMachine.advance(1) }.message.orEmpty(), "reference machine")
    }

    private fun number(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))
}
