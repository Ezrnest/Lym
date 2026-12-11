package lymc.reference

import java.math.BigInteger
import java.nio.file.Files
import java.nio.file.Path
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.installation.HeapRequest
import lymc.toolchain.CompilationSession
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertSame

class NominalFieldReferenceTest {
    @TempDir lateinit var directory: Path

    @Test fun resolvesFieldsFromTheCurrentAllocationAndChecksTheRequestedType() {
        val source = Files.writeString(directory.resolve("Fields.lymx"), """
            package testfields
            import lym.program.computation.*
            import lym.program.heap.*
            import lym.program.places.*
            import lym.program.semantics.*

            private ghost fun valueKey(): ObjectFieldKey #transparent = ObjectFieldKey("testfields.Cell", "value")
            private ghost fun spareKey(): ObjectFieldKey #transparent = ObjectFieldKey("testfields.Cell", "spare")

            private ghost fun description(): ObjectDescription.{0,0} #transparent =
                ObjectDescription.partitioned.{0,0}(Unit, Unit.unit, { _: Unit -> Pair<Nat,Nat> }, [],
                    [ObjectMemberProjection.{0}<Pair<Nat,Nat>>(Nat, storeFirstLens<Nat,Nat>(), Option.some<ObjectFieldKey>(valueKey())),
                     ObjectMemberProjection.{0}<Pair<Nat,Nat>>(Nat, storeSecondLens<Nat,Nat>(), Option.some<ObjectFieldKey>(spareKey()))])

            public ghost fun initial(): Heap.{0}<Unit> #transparent =
                Heap.{0}<Unit>(RefWorld.{0,0}<Unit>([]), emptyAllocationOrigins.{0}(), Store.empty<Type,{ T: Type -> T }>)

            private fun <A: Type> withCell(next: Ref<Unit,ObjectValue<description()>> -> Computation<Unit,Bool,A>):
                Computation<Unit,Bool,A> #transparent =
                Computation.perform<Unit,Bool,Ref<Unit,ObjectValue<description()>>,A>(
                    HeapOp.allocate<Unit,ObjectValue<description()>>(AllocationOrigin.nominal(description()),
                        ObjectValue<description()>((9,17))), next)

            public fun body(): Computation<Unit,Bool,Nat> #transparent =
                withCell<Nat>({ cell: Ref<Unit,ObjectValue<description()>> ->
                    Computation.perform<Unit,Bool,Unit,Nat>(HeapOp.writeField<Unit,Nat>(cell.id,valueKey(),37), { _: Unit ->
                        Computation.perform<Unit,Bool,Nat,Nat>(HeapOp.readField<Unit,Nat>(cell.id,spareKey()), { _: Nat ->
                            Computation.perform<Unit,Bool,Nat,Nat>(HeapOp.readField<Unit,Nat>(cell.id,valueKey()),
                                { value: Nat -> Computation.done<Unit,Bool,Nat>(value) }) }) }) })

            public fun wrongOwner(): Computation<Unit,Bool,Nat> #transparent =
                withCell<Nat>({ cell: Ref<Unit,ObjectValue<description()>> ->
                    Computation.perform<Unit,Bool,Nat,Nat>(HeapOp.readField<Unit,Nat>(cell.id,ObjectFieldKey("Other", "value")),
                        { value: Nat -> Computation.done<Unit,Bool,Nat>(value) }) })

            public fun wrongType(): Computation<Unit,Bool,Bool> #transparent =
                withCell<Bool>({ cell: Ref<Unit,ObjectValue<description()>> ->
                    Computation.perform<Unit,Bool,Bool,Bool>(HeapOp.readField<Unit,Bool>(cell.id,valueKey()),
                        { value: Bool -> Computation.done<Unit,Bool,Bool>(value) }) })
        """.trimIndent())
        fun name(local: String) = LName("testfields.$local")
        val module = CompilationSession().use { session ->
            session.check(listOf(source)).modules.single { it.typeOf(name("body")) != null }
        }
        val initial = LymTerm.Const(name("initial"))
        fun run(entry: String) = ComputationReference(module.computationOf(name(entry)), initial)
        fun transition(driver: ComputationReference) = assertIs<ComputationObservation.HeapTransition>(driver.advance(8)).step

        val execution = run("body")
        val allocated = transition(execution)
        val write = transition(execution)
        val readSpare = transition(execution)
        val readValue = transition(execution)
        assertIs<HeapRequest.WriteField>(write.request)
        assertIs<HeapRequest.ReadField>(readSpare.request)
        assertSame(allocated.after, write.before)
        assertSame(write.after, readSpare.before)
        assertSame(readSpare.after, readValue.before)
        assertEquals(number(17), readSpare.reply)
        assertEquals(number(37), readValue.reply)
        assertEquals(ComputationObservation.Returned(number(37)), execution.advance(8))

        for ((entry, diagnostic) in mapOf("wrongOwner" to "exactly one field", "wrongType" to "different type")) {
            val invalid = run(entry)
            val lastValid = transition(invalid)
            assertContains(assertFailsWith<CoreKernelException> { invalid.advance(8) }.message.orEmpty(), diagnostic)
            assertSame(lastValid.after, invalid.heap)
        }
    }

    private fun number(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))
}
