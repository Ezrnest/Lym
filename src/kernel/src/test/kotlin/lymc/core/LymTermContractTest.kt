package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import kotlin.test.assertSame

class LymTermContractTest {
    @Test
    fun allCoreTermsExposeStableDirectChildContracts() {
        val f = lccTerm { const("Contract.f") }
        val a = lccTerm { const("Contract.a") }
        val b = lccTerm { const("Contract.b") }
        val literal = lccTerm { intLiteral(7) }

        val cases = listOf(
            ChildCase(bound(0, "x"), emptyList()),
            ChildCase(prop(), emptyList()),
            ChildCase(f, emptyList()),
            ChildCase(literal, emptyList()),
            ChildCase(lccTerm { f(a) }, listOf("0:function:${f.render()}", "1:argument:${a.render()}")),
            ChildCase(
                lccTerm { pi("x", nat) { f("x".v) } },
                listOf("0:domain:lym.core.Nat", "1:codomain:(Contract.f x#0)"),
            ),
            ChildCase(
                lccTerm { lam("x", nat) { f("x".v) } },
                listOf("0:domain:lym.core.Nat", "1:body:(Contract.f x#0)"),
            ),
            ChildCase(
                lccTerm { let_("x", nat, a) { f("x".v) } },
                listOf("0:type:lym.core.Nat", "1:value:Contract.a", "2:body:(Contract.f x#0)"),
            ),
            ChildCase(
                lccTerm { proj("Contract.Pair", "first", f(b)) },
                listOf("0:target:(Contract.f Contract.b)"),
            ),
        )

        for (case in cases) {
            assertEquals(case.expectedRoles.size, case.term.childCount, case.term.render())
            assertEquals(case.expectedRoles, case.term.childRoles())
            assertNull(case.term.childAt(case.term.childCount), case.term.render())
        }
    }

    @Test
    fun invalidCoreIndexesAndLevelsAreRejectedAtConstruction() {
        assertFailsWith<IllegalArgumentException> {
            LymTerm.BVar(-1)
        }
        assertFailsWith<IllegalArgumentException> {
            CoreLevel.Fixed(-1)
        }
        assertFailsWith<IllegalArgumentException> {
            CoreLevel.Param(-1)
        }
    }

    @Test
    fun levelSubstitutionRewritesSortsConstantsAndNestedChildren() {
        val term = lccTerm {
            pi("A", type(universe(0))) {
                const("Contract.F", universe(0))(
                    let_("x", type(universe(1)), const("Contract.value", universe(1))) {
                        proj("Contract.Struct", "field", "x".v)
                    },
                )
            }
        }

        val rewritten = term.substituteLevelParams(
            mapOf(
                0 to level(2),
                1 to level(0),
            ),
        )

        assertEquals(
            "(Pi A : Sort 3. (Contract.F.{2} (let x : Sort 1 = Contract.value.{0} in (x#0.field))))",
            rewritten.render(),
        )
    }

    @Test
    fun structuralMetadataTracksLooseBinderAndUniverseParameterBounds() {
        val closed = lccTerm { const("Contract.closed")(zero) }
        val localOnly = lccTerm { lam("x", nat) { "x".v } }
        val mixed = lccTerm {
            pi("A", type(universe(2))) {
                const("Contract.F", universe(1))(bound(2, "outer"), "A".v)
            }
        }

        assertEquals(-1, closed.maxLooseBVarIndex)
        assertEquals(-1, closed.maxUniverseParameterId)
        assertSame(closed, closed.shift(1))
        assertSame(closed, closed.substitute(0, lccTerm { const("Contract.replacement") }))

        assertEquals(-1, localOnly.maxLooseBVarIndex)
        assertSame(localOnly, localOnly.shift(1))

        assertEquals(1, mixed.maxLooseBVarIndex)
        assertEquals(2, mixed.maxUniverseParameterId)
    }

    @Test
    fun looseVariableBoundAccountsForTheDifferentScopesOfLetChildren() {
        val type = LymTerm.BVar(0)
        val value = LymTerm.BVar(1)
        val body = LymTerm.BVar(1)
        val term = LymTerm.Let(type, value, body)

        assertEquals(1, term.maxLooseBVarIndex)
        assertSame(term, term.shift(1, cutoff = 2))
        assertEquals(LymTerm.Let(LymTerm.BVar(0), LymTerm.BVar(2), LymTerm.BVar(1)), term.shift(1, cutoff = 1))
        val replacement = lccTerm { zero }
        assertEquals(LymTerm.Let(replacement, type, replacement), term.substituteTelescope(listOf(replacement)))
    }

    @Test
    fun telescopeSubstitutionReusesAlternatingOpenArgumentsUnderABinder() {
        val first = lccTerm { bound(0)(bound(1)) }
        val second = lccTerm { bound(2)(bound(3)) }
        val body = lccTerm {
            lam("local", nat) { const("Contract.f")(bound(1), bound(2), bound(1), "local".v) }
        }

        val result = body.substituteTelescope(listOf(second, first)) as LymTerm.Lam
        val arguments = result.body.applicationSpine().arguments

        assertSame(arguments[0], arguments[2])
        assertEquals(first.shift(1), arguments[0])
        assertEquals(second.shift(1), arguments[1])
        assertEquals(LymTerm.BVar(0), arguments[3])
    }

    @Test
    fun bindingOperationsTraverseProjectionTargetsAndLeaveLiteralLeavesStable() {
        val literal = lccTerm { intLiteral(42) }
        val term = lccTerm {
            proj("Contract.Struct", "field", bound(0, "x")(literal))
        }

        assertEquals("((x#1 42).field)", term.shift(1).render())
        assertEquals("((Contract.replacement 42).field)", term.substitute(0, lccTerm { const("Contract.replacement") }).render())
    }

    private data class ChildCase(
        val term: LymTerm,
        val expectedRoles: List<String>,
    )

    private fun LymTerm.childRoles(): List<String> =
        buildList {
            forEachChildIndexed { index, role, child ->
                add("$index:$role:${child.render()}")
            }
        }
}
