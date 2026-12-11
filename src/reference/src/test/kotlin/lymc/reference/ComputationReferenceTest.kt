package lymc.reference

import java.math.BigInteger
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LccTermScope
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.lccInductive
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.succ
import lymc.core.type
import lymc.core.universeParam
import lymc.installation.HeapRequest
import lymc.installation.ModuleInstallation
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class ComputationReferenceTest {
    private val computation = LName("lym.program.computation.Computation")
    private val heap = LName("lym.program.computation.HeapOp")
    private val ref = LName("lym.program.identity.Ref")
    private val entry = LName("reference.caught")
    private val escaping = LName("reference.escaping")
    private val observed = LName("reference.Observed")
    private val result = LymTerm.Const(observed)
    private val nat = LymTerm.Const(CorePrelude.NAT)
    private val unit = LymTerm.Const(CorePrelude.UNIT)
    private val unitReply = LymTerm.Const(CorePrelude.UNIT.child("unit"))
    private val h = universeParam(0)
    private val zero = level(0)
    private val reference = lccTerm { const(ref, zero, zero)(unit, nat) }
    private val cell = lccTerm { const(ref.child("intro"), zero, zero)(unit, nat, number(0)) }

    @Test fun theHandlerContinuesFromTheActualRaiseWithTheNextReply() {
        val module = install()
        val execution = ComputationReference(module.computationOf(entry, arguments = listOf(cell, number(17))))
        assertEquals(ComputationObservation.Yielded, execution.advance(1))
        val write = assertIs<HeapRequest.Write>(assertIs<ComputationObservation.AwaitingReply>(execution.advance(4)).request)
        assertEquals(cell, write.reference)
        assertEquals(number(37), write.value)
        assertFailsWith<CoreKernelException> { execution.reply(number(99)) }
        assertEquals(write, assertIs<ComputationObservation.AwaitingReply>(execution.advance(4)).request)

        // The driver observes a caller-provided reply, with the caller retaining its post-write state.
        val afterWrite = write.value
        execution.reply(unitReply)
        val read = assertIs<HeapRequest.Read>(assertIs<ComputationObservation.AwaitingReply>(execution.advance(4)).request)
        assertEquals(cell, read.reference)
        execution.reply(afterWrite)
        val expected = lccTerm { const(observed.child("intro"))(number(37), number(17)) }
        assertEquals(ComputationObservation.Returned(expected), execution.advance(4))
    }

    @Test fun aRaiseOutsideAHandlerRetainsTheOriginalError() {
        val execution = ComputationReference(install().computationOf(escaping, arguments = listOf(number(23))))
        assertEquals(ComputationObservation.Raised(number(23)), execution.advance(2))
        assertEquals(ComputationObservation.Raised(number(23)), execution.advance(2))
    }

    private fun install() = ModuleInstallation().install("reference") {
        inductive(lccInductive(nat.name.value, type(0)) {
            constructor(nat.name.child("Zero").value, nat)
            constructor(nat.name.child("Succ").value, LymTerm.Pi(nat, nat))
        })
        bindNaturalLiterals()
        inductive(lccInductive(unit.name.value, type(0)) { constructor(unitReply.name.value, unit) })
        inductive(lccInductive(observed.value, type(0)) {
            constructor(observed.child("intro").value, LymTerm.Pi(nat, LymTerm.Pi(nat, result)))
        })

        val s = universeParam(1)
        val refSort = lccTerm { pi("S", type(s)) { pi("A", type(h)) { type(0) } } }
        val refIntro = lccTerm { pi("S", type(s)) { pi("A", type(h)) {
            pi("id", nat) { const(ref, s, h)("S".v, "A".v) }
        } } }
        inductive(UncheckedInductive(ref, refSort, listOf(UncheckedConstructor(ref.child("intro"), refIntro)),
            universeParameters = listOf(1, 0), parameterCount = 2))
        val heapType = lccTerm { pi("S", type(0)) { pi("X", type(h)) { type(h.succ()) } } }
        val read = lccTerm { pi("S", type(0)) { pi("T", type(h)) {
            pi("cell", const(ref, zero, h)("S".v, "T".v)) { const(heap, h)("S".v, "T".v) }
        } } }
        val write = lccTerm { pi("S", type(0)) { pi("T", type(h)) {
            pi("cell", const(ref, zero, h)("S".v, "T".v)) { pi("value", "T".v) {
                const(heap, h)("S".v, unit)
            } }
        } } }
        inductive(UncheckedInductive(heap, heapType,
            listOf(UncheckedConstructor(heap.child("read"), read), UncheckedConstructor(heap.child("write"), write)),
            universeParameters = listOf(0), parameterCount = 1))

        val computationType = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("A", type(h)) { type(h.succ()) } } } }
        val done = case { pi("value", "A".v) { computation("A".v, h) } }
        val raise = case { pi("error", "E".v) { computation("A".v, h) } }
        val handle = case { pi("first", computation("A".v, h)) {
            pi("handler", pi("e", "E".v) { computation("A".v, h) }) { computation("A".v, h) }
        } }
        val bind = sequenceCase { computation("X".v, h) }
        val perform = sequenceCase { const(heap, h)("S".v, "X".v) }
        inductive(UncheckedInductive(computation, computationType,
            listOf("done" to done, "perform" to perform, "bind" to bind, "raise" to raise, "handle" to handle)
                .map { (name, signature) -> UncheckedConstructor(computation.child(name), signature) },
            universeParameters = listOf(0), parameterCount = 2))

        val returns = lccTerm { const(computation, zero)(unit, nat, result) }
        val body = lccTerm { lam("cell", reference) { lam("issue", nat) {
            val writeThenRaise = const(computation.child("perform"), zero)(unit, nat, unit, result,
                const(heap.child("write"), zero)(unit, nat, "cell".v, number(37)),
                lam("ignored", unit) { const(computation.child("raise"), zero)(unit, nat, result, "issue".v) })
            val unreachable = lam("value", result) { const(computation.child("done"), zero)(unit, nat, result, "value".v) }
            val protected = const(computation.child("bind"), zero)(unit, nat, result, result, writeThenRaise, unreachable)
            val handler = lam("caught", nat) { const(computation.child("perform"), zero)(unit, nat, nat, result,
                const(heap.child("read"), zero)(unit, nat, "cell".v),
                lam("value", nat) { const(computation.child("done"), zero)(unit, nat, result,
                    const(observed.child("intro"))("value".v, "caught".v)) }) }
            const(computation.child("handle"), zero)(unit, nat, result, protected, handler)
        } } }
        define(UncheckedDeclaration(entry, LymTerm.Pi(reference, LymTerm.Pi(nat, returns)), body))
        define(UncheckedDeclaration(escaping, LymTerm.Pi(nat, returns), lccTerm { lam("error", nat) {
            const(computation.child("raise"), zero)(unit, nat, result, "error".v)
        } }))
    }

    private fun case(body: LccTermScope.() -> LymTerm) = lccTerm {
        pi("S", type(0)) { pi("E", type(0)) { pi("A", type(h), body) } }
    }

    private fun sequenceCase(first: LccTermScope.() -> LymTerm) = lccTerm {
        pi("S", type(0)) { pi("E", type(0)) { pi("X", type(h)) { pi("A", type(h)) {
            pi("first", first()) {
                pi("next", pi("reply", "X".v) { computation("A".v, h) }) { computation("A".v, h) }
            }
        } } } }
    }

    private fun LccTermScope.computation(result: LymTerm, level: CoreLevel): LymTerm =
        const(computation, level)("S".v, "E".v, result)

    private fun number(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))
}
