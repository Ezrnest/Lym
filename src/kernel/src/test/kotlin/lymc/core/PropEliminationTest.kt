package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class PropEliminationTest {
    @Test
    fun polymorphicChoiceCanReturnDataOnlyWhenItsSortCannotBeProp() {
        val kernel = kernelWithNat()
        fun choice(name: String, result: LymTerm) {
            kernel.checkInductive(lccInductive(name, result, universeParameters = listOf(0)) {
                constructor("$name.left", const(name, universe(0)))
                constructor("$name.right", const(name, universe(0)))
            })
        }
        choice("Elimination.MaybeProp", sort(universeParam(0)))
        choice("Elimination.Data", type(universeParam(0)))

        val context = CoreContext.empty
        fun distinguish(name: String, vararg levels: CoreLevel) = lccTerm {
            val motive = lam("x", const(name, level(0))) { nat }
            const("$name.rec", *levels)(motive, zero, succ(zero), const("$name.right", level(0)))
        }
        assertFailsWith<CoreKernelException> { kernel.infer(context, distinguish("Elimination.MaybeProp", level(0), level(1))) }
        assertFailsWith<CoreKernelException> { kernel.infer(context, distinguish("Elimination.MaybeProp", level(0))) }

        val proposition = lccTerm { const("Elimination.MaybeProp", level(0)) }
        val left = lccTerm { const("Elimination.MaybeProp.left", level(0)) }
        val right = lccTerm { const("Elimination.MaybeProp.right", level(0)) }
        val proof = lccTerm {
            const("Elimination.MaybeProp.rec", level(0))(lam("p", proposition) { proposition }, left, right, right)
        }
        kernel.checkTerm(context, proof, proposition)

        val result = distinguish("Elimination.Data", level(0), level(1))
        val natural = lccTerm { nat }
        kernel.checkTerm(context, result, natural)
        assertEquals(compactNat(1), kernel.normalize(context, natural, result))
    }

    @Test
    fun aPolymorphicSingletonMayEliminateWhenItsFieldIsAProofAtLevelZero() {
        val kernel = kernelWithNat()
        val u = universeParam(0)
        val box = LName("Elimination.Box")
        kernel.checkInductive(lccInductive(box.value, lccTerm { sort(u) to sort(u) },
            parameterCount = 1, universeParameters = listOf(0)) {
            constructor(box.child("mk").value, pi("A", sort(u)) { "A".v to const(box, u)("A".v) })
        })
        val context = CoreContext.empty.extend("P", prop()).extend("h", bound(0))
        val term = lccTerm {
            val proof = const(box.child("mk"), level(0))(bound(1), bound(0))
            val motive = lam("x", const(box, level(0))(bound(1))) { nat }
            const(box.child("rec"), level(0), level(1))(bound(1), motive, lam("h", bound(1)) { zero }, proof)
        }
        kernel.checkTerm(context, term, lccTerm { nat })
        assertEquals(compactNat(0), kernel.normalize(context, lccTerm { nat }, term))
    }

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

    @Test
    fun polymorphicRecursorHasOneMotivePolicyAtEveryInstantiation() {
        val kernel = LymKernel.create()
        val truth = LName("Elimination.Truth")
        val evidence = truth.child("intro")
        kernel.checkInductive(lccInductive(truth.value, prop()) {
            constructor(evidence.value, LymTerm.Const(truth))
        })

        val parameter = universeParam(0)
        val cases = listOf(
            Triple("Symbolic", parameter, CoreRecursorMotivePolicy.PROP_ONLY),
            Triple("Impredicative", level(1).imax(parameter), CoreRecursorMotivePolicy.PROP_ONLY),
            Triple("Positive", level(1).max(parameter), CoreRecursorMotivePolicy.LARGE),
        )
        for ((name, resultLevel, policy) in cases) {
            val family = LName("Elimination.$name")
            val first = family.child("first")
            val second = family.child("second")
            val rec = family.child("rec")
            val result = LymTerm.Const(family, listOf(parameter))
            kernel.checkInductive(lccInductive(family.value, sort(resultLevel), universeParameters = listOf(0)) {
                constructor(first.value, result)
                constructor(second.value, result)
            })
            assertEquals(policy, assertNotNull(kernel.environment.lookupRecursorByName(rec)).motivePolicy)

            for (actual in listOf(level(0), level(2))) {
                val target = LymTerm.Const(family, listOf(actual))
                val recLevels = if (policy == CoreRecursorMotivePolicy.LARGE) arrayOf(actual, level(0)) else arrayOf(actual)
                val propositionResult = lccTerm {
                    const(rec, *recLevels)(
                        lam("subject", target) { const(truth) }, const(evidence), const(evidence), const(first, actual),
                    )
                }
                kernel.checkTerm(CoreContext.empty, propositionResult, LymTerm.Const(truth))

                if (policy == CoreRecursorMotivePolicy.PROP_ONLY) {
                    val dataMotive = lccTerm { lam("subject", target) { prop } }
                    val invalid = lccTerm { const(rec, actual)(dataMotive, const(truth), const(truth), const(first, actual)) }
                    assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, invalid) }
                } else {
                    val dataResult = lccTerm {
                        const(rec, actual, level(1))(
                            lam("subject", target) { prop }, const(truth), const(truth), const(first, actual),
                        )
                    }
                    kernel.checkTerm(CoreContext.empty, dataResult, prop())
                    assertEquals(LymTerm.Const(truth), kernel.normalize(CoreContext.empty, prop(), dataResult))
                }
            }
        }
    }

    @Test
    fun polymorphicSingletonKeepsProjectionWhenItsFieldIsAProofAtZero() {
        val kernel = LymKernel.create()
        val family = LName("Elimination.Box")
        val intro = family.child("intro")
        val field = family.child("item")
        val parameter = universeParam(0)
        kernel.checkInductive(lccInductive(family.value, lccTerm {
            pi("A", sort(parameter)) { sort(parameter) }
        }, parameterCount = 1, universeParameters = listOf(0)) {
            constructor(intro.value, lccTerm {
                pi("A", sort(parameter)) { pi("item", "A".v) { const(family, parameter)("A".v) } }
            })
            record("item")
        })
        assertNotNull(kernel.environment.lookup(field))
        for (actual in listOf(level(0), level(1))) {
            val context = CoreContext.empty.extend("A", sort(actual)).extend("item", LymTerm.BVar(0))
            val item = LymTerm.BVar(0)
            val carrier = LymTerm.BVar(1)
            val projection = lccTerm { const(field, actual)(carrier, const(intro, actual)(carrier, item)) }
            kernel.checkTerm(context, projection, carrier)
        }
    }
}
