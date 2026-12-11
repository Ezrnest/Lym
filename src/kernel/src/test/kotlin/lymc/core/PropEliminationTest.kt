package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class PropEliminationTest {
    @Test
    fun emptyAndSingletonAllowLargeEliminationAndSingletonComputes() {
        val kernel = LymKernel.create()
        val empty = LymTerm.Const(LName("Elimination.Empty"))
        val single = LymTerm.Const(LName("Elimination.Single"))
        val intro = LymTerm.Const(single.name.child("intro"))
        val proofRecord = LymTerm.Const(LName("Elimination.ProofRecord"))
        kernel.checkInductive(lccInductive(empty.name.value, prop()) {})
        kernel.checkInductive(lccInductive(single.name.value, prop()) {
            constructor(intro.name.value, single)
        })
        kernel.checkInductive(lccInductive(proofRecord.name.value, prop()) {
            constructor(proofRecord.name.child("intro").value, lccTerm { empty to proofRecord })
            record("proof")
        })
        assertNotNull(kernel.environment.lookup(proofRecord.name.child("proof")))

        val fromEmpty = lccTerm {
            const(empty.name.child("rec"), level(1))(lam("h", empty) { prop }, bound(0))
        }
        kernel.checkTerm(CoreContext.empty.extend("h", empty), fromEmpty, prop())
        val fromSingle = lccTerm {
            const(single.name.child("rec"), level(1))(lam("h", single) { prop }, empty, intro)
        }
        kernel.checkTerm(CoreContext.empty, fromSingle, prop())
        assertEquals(empty, kernel.normalize(CoreContext.empty, prop(), fromSingle))
    }

    @Test
    fun existentialEliminatesToAPropositionButCannotReturnItsWitness() {
        val kernel = LymKernel.create()
        val exists = LymTerm.Const(LName("Elimination.Exists"))
        val pack = LymTerm.Const(exists.name.child("pack"))
        val rec = LymTerm.Const(exists.name.child("rec"))
        val witness = LymTerm.Const(exists.name.child("witness"))
        kernel.checkInductive(lccInductive(exists.name.value, prop()) {
            constructor(pack.name.value, lccTerm { prop to exists })
            record("witness")
        })
        val checked = assertNotNull(kernel.environment.lookupInductive(exists.name))
        assertFalse(checked is LRecordClass)
        assertNull(kernel.environment.lookup(witness.name))
        assertFailsWith<CoreKernelException> {
            LRecordClass(checked.declaration, checked.constructors, checked.parameterCount,
                checked.recursor, pack.name, listOf("witness"), listOf(witness.name))
        }
        val proof = pack.app(exists)
        val valid = lccTerm {
            rec(lam("h", exists) { exists }, lam("P", prop) { pack("P".v) }, proof)
        }
        kernel.checkTerm(CoreContext.empty, valid, exists)
        val extract = lccTerm {
            rec(lam("h", exists) { prop }, lam("P", prop) { "P".v }, proof)
        }
        assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, extract) }
        assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, witness.app(proof)) }
    }
}
