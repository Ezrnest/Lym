package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.test.assertNull

class CoreTermEqualityTest {
    @Test
    fun proofDagSharesOnlyIdenticalSyntaxAndKeepsLocalBinderInformation() {
        val domain = LymTerm.Sort(CoreLevel.Fixed(0))
        fun identity(name: String) = LymTerm.Lam(name, domain, LymTerm.BVar(0,name))
        val proof = identity("x").apps(listOf(identity("x"),identity("y")))
        val shared = proof.shareSubterms().applicationSpine()
        assertSame(shared.head,shared.arguments[0])
        assertEquals("y",(shared.arguments[1] as LymTerm.Lam).nameHint)
        assertTrue(proof.sameStructure(shared.rebuild()))

        val open = LymTerm.Lam("x",domain,LymTerm.BVar(1)).underOwnBinders(2)
        assertTrue(open.sameStructure(LymTerm.BVar(2).app(LymTerm.BVar(0))))
    }

    @Test
    fun applicationSpineKeepsArgumentsInOrderAtEachArity() {
        val head = LymTerm.BVar(12)
        for (arity in listOf(0, 1, 2, 3, 16, 4096)) {
            val arguments = List(arity) { LymTerm.BVar(it) }
            val term = head.apps(arguments)
            val spine = term.applicationSpine()

            assertSame(head, term.applicationHead())
            assertSame(head, spine.head)
            assertEquals(arguments, spine.arguments)
            assertTrue(spine.rebuild().sameStructure(term))
        }
    }

    @Test
    fun lymTermNameHintsDefaultToNullAndEmptyHintsNormalizeToNull() {
        assertNull(LymTerm.BVar(0).nameHint)
        assertNull(LymTerm.BVar(0, "").nameHint)
        assertNull(LymTerm.Pi(lccTerm { nat }, lccTerm { nat }).nameHint)
        assertNull(LymTerm.Pi("", lccTerm { nat }, lccTerm { nat }).nameHint)
        assertNull(LymTerm.Lam(lccTerm { nat }, lccTerm { bound(0) }).nameHint)
        assertNull(LymTerm.Let(lccTerm { nat }, lccTerm { zero }, lccTerm { bound(0) }).nameHint)
        assertNull(CoreBinding(lccTerm { nat }).nameHint)
        assertNull(CoreBinding("", lccTerm { nat }).nameHint)
    }

    @Test
    fun lymTermNameHintsDoNotParticipateInDataClassEquality() {
        assertEquals(LymTerm.BVar(0, "x"), LymTerm.BVar(0, "y"))
        assertEquals(
            lccTerm { pi("x", nat) { "x".v } },
            lccTerm { pi("y", nat) { "y".v } },
        )
        assertEquals(
            lccTerm { lam("x", nat) { "x".v } },
            lccTerm { lam("y", nat) { "y".v } },
        )
        assertEquals(
            lccTerm { let_("x", nat, zero) { "x".v } },
            lccTerm { let_("y", nat, zero) { "y".v } },
        )
    }

    @Test
    fun structuralLetReductionKeepsReferencesToTheCorrectBinders() {
        val natType = lccTerm { nat }
        val wrapped = lccTerm {
            lam("outer", natType) {
                let_("alias", natType, "outer".v) {
                    lam("inner", natType) { "alias".v }
                }
            }
        }
        val outer = lccTerm { lam("outer", natType) { lam("inner", natType) { "outer".v } } }
        val inner = lccTerm { lam("outer", natType) { lam("inner", natType) { "inner".v } } }

        assertFalse(wrapped.sameStructure(outer))
        assertTrue(wrapped.sameStructure(outer, reduceLets = true))
        assertTrue(outer.sameStructure(wrapped, reduceLets = true))
        assertFalse(wrapped.sameStructure(inner, reduceLets = true))
    }

    @Test
    fun structuralLetReductionHonorsItsBudget() {
        val type = lccTerm { nat }
        val bottom = lccTerm { zero }
        var nested = bottom
        repeat(512) { nested = LymTerm.Let(type, bottom, nested) }

        assertTrue(nested.sameStructure(bottom, reduceLets = true))
        assertFalse(LymTerm.Let(type, bottom, nested).sameStructure(bottom, reduceLets = true))
    }

    @Test
    fun contextBindingNameHintsDoNotParticipateInDataClassEquality() {
        assertEquals(
            lccContext { bind("x", nat) },
            lccContext { bind("y", nat) },
        )
    }
}
