package lymc.elab

import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.equivalentTo
import lymc.core.imax
import lymc.core.lccInductive
import lymc.core.level
import lymc.core.max
import lymc.core.succ
import lymc.core.type
import lymc.core.universeParam

class TelescopeInferenceTest {
    @Test fun resultConstraintsDoNotMixArgumentsFromDifferentCalls() {
        val relation = LymTerm.Const(LName("Same"))
        val read = LymTerm.Const(LName("read"))
        val lookup = LymTerm.Const(LName("lookup"))
        val element = LymTerm.Const(LName("Element"))
        val size = LymTerm.Const(LName("size"))
        val pattern = LymTerm.App(LymTerm.App(relation, LymTerm.App(read, bound(0))), bound(1))
        val expected = LymTerm.App(LymTerm.App(relation, LymTerm.App(lookup, element)), element)
        val inference = TelescopeInference(2, emptyList())

        assertFalse(inference.match(pattern, expected, 2))
        assertEquals(element, inference.arguments[0])
        assertNull(inference.arguments[1])
        inference.match(LymTerm.App(read, bound(0)), LymTerm.App(read, size), 2)
        assertEquals(size, inference.arguments[1])
    }

    @Test fun delayedFamilyEquationsDoNotEscapeAFailedHeadMatch() {
        val kernel = LymKernel.create()
        val u = universeParam(0)
        val v = universeParam(1)
        kernel.checkInductive(lccInductive("Box", type(u), universeParameters = listOf(0)) {})
        fun box(level: CoreLevel) = LymTerm.Const(LName("Box"), listOf(level))
        val inference = TelescopeInference(1, listOf(0, 1), environment = kernel.environment)
        val candidate = LymTerm.App(LymTerm.App(bound(0), box(u.max(v))), box(level(1)))
        val actual = LymTerm.App(LymTerm.App(LymTerm.Const(LName("f")), box(level(2))), box(level(3)))
        assertFalse(inference.match(candidate, actual, 1))
        assertNull(inference.arguments[0])
        assertTrue(inference.match(box(u), box(level(1)), 0))
        assertNull(inference.levels[1])
        assertTrue(inference.match(box(u.max(v)), box(level(3)), 0))
        assertEquals(level(3), inference.levels[1])
    }

    private val u = universeParam(0)
    private val v = universeParam(1)
    private val w = universeParam(2)
    private val family = LName("Witness")
    private val environment = LymKernel.create().apply {
        checkInductive(lccInductive(family.value, type(u), universeParameters = listOf(0)) {})
    }.environment

    private fun inference() = TelescopeInference(1, listOf(0, 1, 2), environment = environment)
    private fun witness(level: CoreLevel) = LymTerm.Const(family, listOf(level))

    @Test fun successorInferenceRequiresAnExactPredecessorAcrossAllCallerLevels() {
        for ((actual, expected) in listOf(
            level(1).max(w.succ()) to w,
            w.succ().max(v.succ()) to w.max(v),
            w.succ().imax(v.succ()) to w.max(v),
        )) {
            val rigid = inference()
            assertTrue(rigid.match(witness(u.succ()), witness(actual), 0))
            assertEquals(expected, rigid.levels[0])
            val sort = inference()
            assertTrue(sort.match(LymTerm.Sort(u.succ()), LymTerm.Sort(actual), 0, sort = LevelRelation.AT_LEAST))
            assertEquals(expected, sort.argumentSorts()[0])
            assertTrue(sort.match(LymTerm.Sort(u.succ()), LymTerm.Sort(actual), 0, sort = LevelRelation.AT_MOST))
            assertEquals(expected, sort.levels[0])
        }
        for (actual in listOf(level(0), w, level(1).max(w), w.imax(v.succ()), v.succ().imax(w))) {
            assertNull(actual.exactPredecessor())
            val solver = inference()
            assertFalse(solver.match(witness(u.succ()), witness(actual), 0))
            assertNull(solver.levels[0])
        }
    }

    @Test fun maximaUseBoundsAcrossEquationsWithoutPairingOperandsByPosition() {
        // Caller levels deliberately reuse the ids of the unknowns.
        val upper = u.succ().max(v)
        val solver = inference()
        assertTrue(solver.match(witness(u.max(v)), witness(upper), 0))
        assertTrue(solver.levels.isEmpty())
        assertTrue(solver.match(witness(v.max(w)), witness(u), 0))
        assertEquals(upper, solver.levels[0])
        assertNull(solver.levels[1])
        assertNull(solver.levels[2])
        assertTrue(solver.match(witness(w), witness(level(0)), 0))
        assertEquals(u, solver.levels[1])
    }

    @Test fun independentCallerParametersDetermineEveryPartOfAJoinedMaximum() {
        // The ids 0, 1, 2 belong to the caller on the right, and to unknowns on the left.
        val total = u.max(v).max(w)
        val caps = listOf(v, w, u)
        for (totalFirst in listOf(true, false)) for (pattern in listOf(u.max(v).max(w), w.max(v.max(u)))) {
            val solver = inference()
            fun combined() = assertTrue(solver.match(witness(pattern), witness(total), 0))
            if (totalFirst) combined()
            for ((i, cap) in caps.withIndex()) {
                assertTrue(solver.match(LymTerm.Sort(universeParam(i)), LymTerm.Sort(cap), 0, sort = LevelRelation.AT_MOST))
            }
            if (!totalFirst) combined()
            assertEquals(caps, (0..2).map { solver.levels[it] })
        }
    }

    @Test fun onlyVariablesRequiredForZeroCanForceAnotherMaximumOperand() {
        val target = u.max(v)
        val conditional = u.imax(v)
        val solver = inference()
        assertTrue(solver.match(witness(u.max(v)), witness(target), 0))
        assertTrue(solver.match(LymTerm.Sort(v), LymTerm.Sort(conditional), 0, sort = LevelRelation.AT_MOST))
        assertTrue(solver.match(LymTerm.Sort(u), LymTerm.Sort(u), 0, sort = LevelRelation.AT_MOST))
        assertEquals(u, solver.levels[0])
        // v and imax(u, v) are both possible right operands.
        assertNull(solver.levels[1])

        for (solution in listOf(level(0), w)) {
            val loose = inference()
            assertTrue(loose.match(witness(u.max(v)), witness(w), 0))
            assertTrue(loose.match(LymTerm.Sort(v), LymTerm.Sort(w), 0, sort = LevelRelation.AT_MOST))
            assertTrue(loose.levels.isEmpty())
            assertTrue(loose.match(witness(u), witness(solution), 0))
            assertTrue(loose.match(witness(v), witness(w), 0))
        }
        val impossible = inference()
        assertTrue(impossible.match(witness(u.max(v)), witness(target), 0))
        assertTrue(impossible.match(LymTerm.Sort(u), LymTerm.Sort(w), 0, sort = LevelRelation.AT_MOST))
        assertFalse(impossible.match(LymTerm.Sort(v), LymTerm.Sort(u), 0, sort = LevelRelation.AT_MOST))
    }

    @Test fun equalConditionalMaximaForceTheSameParametersToVanish() {
        val z = universeParam(3)
        for (total in listOf(w, w.max(z), z.max(w))) {
            val solver = inference()
            assertTrue(solver.match(witness(u.imax(v)), witness(total), 0))
            assertTrue(total.equivalentTo(solver.levels.getValue(1)))
            assertNull(solver.levels[0])
            assertTrue(solver.match(witness(u), witness(total), 0))
        }
        // A conditional target can require only z to vanish. Do not equate
        // the right side with the whole target or its left operand.
        val target = w.imax(z)
        for (choice in listOf(z, target)) {
            val loose = inference()
            assertTrue(loose.match(witness(u.imax(v)), witness(target), 0))
            assertTrue(loose.match(witness(u), witness(w), 0))
            assertNull(loose.levels[1])
            assertTrue(loose.match(witness(v), witness(choice), 0))
        }
        val positive = inference()
        assertTrue(positive.match(witness(u.imax(v)), witness(w.succ()), 0))
        assertTrue(positive.match(witness(u), witness(w.succ()), 0))
        assertNull(positive.levels[1])
        assertTrue(positive.match(witness(v), witness(level(1)), 0))
    }

    @Test fun imaxUsesItsRightGuardBeforePropagatingTheLeftOperand() {
        val zero = inference()
        assertTrue(zero.match(witness(u.imax(v)), witness(level(0)), 0))
        assertEquals(mapOf(1 to level(0)), zero.levels)
        assertTrue(zero.match(witness(u), witness(w.succ()), 0))

        val positive = inference()
        assertTrue(positive.match(witness(u.imax(v)), witness(w.succ()), 0))
        assertTrue(positive.match(witness(u), witness(w), 0))
        assertEquals(w.succ(), positive.levels[1])

        val guarded = inference()
        assertTrue(guarded.match(witness(u.imax(v)), witness(w), 0))
        assertTrue(guarded.match(witness(v), witness(w), 0))
        assertNull(guarded.levels[0])
        val impossible = inference()
        assertTrue(impossible.match(witness(u.imax(v)), witness(w.succ()), 0))
        assertFalse(impossible.match(witness(v), witness(w), 0))
    }

    @Test fun aMaximumCanForceItsOtherOperandOnlyWhereTheTargetIsPositive() {
        val target = w.succ().imax(w)
        for (pattern in listOf(u.max(v), v.max(u), u.imax(v))) {
            for (knownFirst in listOf(true, false)) {
                val solver = inference()
                if (knownFirst) assertTrue(solver.match(witness(u), witness(w), 0))
                assertTrue(solver.match(witness(pattern), witness(target), 0))
                if (!knownFirst) assertTrue(solver.match(witness(u), witness(w), 0))
                assertEquals(mapOf(0 to w, 1 to target), solver.levels)
            }
        }

        // An upper bound alone suffices. Do not equate ids across the two scopes.
        val bounded = inference()
        assertTrue(bounded.match(witness(u.max(v)), witness(target), 0))
        assertTrue(bounded.match(LymTerm.Sort(u), LymTerm.Sort(w), 0, sort = LevelRelation.AT_MOST))
        assertEquals(mapOf(1 to target), bounded.levels)

        // The left side of imax is unconstrained at w = 0. Both solutions work.
        for (candidate in listOf(target, w.succ())) {
            val loose = inference()
            assertTrue(loose.match(witness(v.imax(u)), witness(target), 0))
            assertTrue(loose.match(witness(u), witness(w), 0))
            assertNull(loose.levels[1])
            assertTrue(loose.match(witness(v), witness(candidate), 0))
        }
    }

    @Test fun aNonRigidHeadCannotPickOneOfSeveralValidLevelAssignmentsByShape() {
        val projection = LName("Witness.field")
        val pattern = v.imax(u)
        val actual = w.succ().imax(w)
        val solver = inference()
        assertTrue(solver.match(witness(u), witness(w), 0))
        assertTrue(solver.match(witness(pattern), witness(actual), 0))
        assertFalse(solver.matchLevel(pattern, actual, projection))
        assertNull(solver.levels[1])
        assertTrue(solver.matchLevel(v, actual))
        assertTrue(solver.matchLevel(pattern, actual, projection))

        val invariant = inference()
        assertTrue(invariant.match(LymTerm.Sort(pattern), LymTerm.Sort(actual), 0))
        assertTrue(invariant.levels.isEmpty())
        val occurrence = TelescopeInference(0, listOf(0, 1))
        assertTrue(occurrence.matchLevel(pattern, actual, projection))
        assertTrue(occurrence.matchLevel(u, w))
        assertEquals(mapOf(0 to w), occurrence.levels)
        assertTrue(occurrence.matchLevel(v, w.succ()))
        assertEquals(mapOf(0 to w, 1 to w.succ()), occurrence.levels)
        val forced = TelescopeInference(0, listOf(0, 1))
        assertTrue(forced.matchLevel(pattern, w.succ().succ(), projection))
        assertTrue(forced.matchLevel(u, w.succ()))
        assertEquals(w.succ().succ(), forced.levels[1])
    }

    @Test fun imaxRejectsIncompatibleConditionalUpperAndLowerBoundsInEitherOrder() {
        val z = universeParam(3)
        for (boundFirst in listOf(true, false)) {
            val guard = inference()
            fun limit() = guard.match(LymTerm.Sort(v), LymTerm.Sort(w), 0, sort = LevelRelation.AT_MOST)
            fun demand() = guard.match(witness(u.imax(v)), witness(w.max(z)), 0)
            assertTrue(if (boundFirst) limit() else demand())
            assertFalse(if (boundFirst) demand() else limit())

            val minimum = inference()
            fun large() = minimum.match(LymTerm.Sort(u), LymTerm.Sort(w.succ()), 0, sort = LevelRelation.AT_LEAST)
            fun small() = minimum.match(witness(u.imax(v)), witness(w), 0)
            assertTrue(minimum.match(witness(v), witness(w), 0))
            assertTrue(if (boundFirst) large() else small())
            assertFalse(if (boundFirst) small() else large())
        }
    }

    @Test fun aSortUpperBoundOnlyDeterminesALevelWhenTheLowerBoundMeetsIt() {
        val solver = inference()
        val maximum = LymTerm.Sort(u.max(v))
        assertTrue(solver.match(maximum, LymTerm.Sort(w.succ()), 0, sort = LevelRelation.AT_MOST))
        assertTrue(solver.levels.isEmpty())
        assertTrue(solver.match(witness(u), witness(w), 0))
        assertNull(solver.levels[1])
        assertTrue(solver.match(maximum, LymTerm.Sort(w.succ()), 0, sort = LevelRelation.AT_LEAST))
        assertEquals(w.succ(), solver.levels[1])

        val loose = inference()
        assertTrue(loose.match(maximum, LymTerm.Sort(w.succ()), 0, sort = LevelRelation.AT_LEAST))
        assertTrue(loose.match(witness(u), witness(w), 0))
        assertNull(loose.levels[1])
    }

    @Test fun aFailedHeadMatchRestoresOldEquationsAndDiscardsNewSolutions() {
        val solver = inference()
        assertTrue(solver.match(witness(u.max(v)), witness(w.succ()), 0))
        val pattern = LymTerm.App(LymTerm.App(bound(0), witness(u)), witness(level(1)))
        val actual = LymTerm.App(LymTerm.App(LymTerm.Const(LName("f")), witness(w)), witness(level(2)))
        assertFalse(solver.match(pattern, actual, 1))
        assertTrue(solver.levels.isEmpty())
        val diagnostic = solver.unresolvedUniverse("choose")
        assertContains(diagnostic, "argument 1 (Witness level 1) requires max(?1, ?2) = (u2 + 1)")
        assertFalse("expected result" in diagnostic)
        assertTrue(solver.match(witness(v), witness(w), 0))
        assertEquals(w.succ(), solver.levels[0])
    }
}
