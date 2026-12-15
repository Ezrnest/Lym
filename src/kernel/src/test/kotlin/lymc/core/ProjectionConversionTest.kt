package lymc.core

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue
import kotlin.test.assertFailsWith

class ProjectionConversionTest {
    private val kernel = kernelWithTestData()
    private val bool = CorePrelude.boolType()
    private val yes = CorePrelude.trueValue()
    private val no = CorePrelude.falseValue()
    private val box = LName("Projection.Box")
    private val pack = box.child("make")
    private val read = LName("Projection.read")
    private val slow = LName("Projection.slow")

    init {
        kernel.checkInductive(lccInductive(box.value, type(0)) {
            constructor(pack.value, lccTerm { bool to (bool to const(box)) })
            record("ignored", "result")
        })
        val boxType = LymTerm.Const(box)
        val eliminate = LymTerm.Const(box.child("rec"), listOf(level(1)))
        val select = eliminate.app(LymTerm.Lam(boxType, bool)).app(LymTerm.Lam(bool, LymTerm.Lam(bool, bound(0))))
        kernel.checkDeclaration(UncheckedDeclaration(read, LymTerm.Pi(boxType, bool), select))

        // A checked, terminating computation which cannot finish within the test budget.
        val nat = LymTerm.Const(CorePrelude.NAT)
        val fold = LymTerm.Const(CorePrelude.NAT.child("rec"), listOf(level(1)))
        val body = fold.app(LymTerm.Lam(nat, bool)).app(yes).app(LymTerm.Lam(nat, LymTerm.Lam(bool, bound(0))))
        kernel.checkDeclaration(UncheckedDeclaration(slow, LymTerm.Pi(nat, bool), body))
    }

    private fun project(first: LymTerm, second: LymTerm): LymTerm =
        LymTerm.Const(read).app(LymTerm.Const(pack).app(first).app(second))

    private fun expensive(n: Int) = LymTerm.Const(slow).app(compactNat(n))

    private fun equal(left: LymTerm, right: LymTerm, context: CoreContext = CoreContext.empty) =
        kernel.typeQueries().withNormalizationBudget(1024, 1024) { kernel.isDefEq(context, bool, left, right) }

    @Test fun comparingConcreteFieldsIgnoresUnselectedComputationsButChecksBothReceivers() {
        val left = project(expensive(100_000), yes)
        val right = project(expensive(100_001), yes)
        val reads = mutableSetOf<LName>()
        kernel.observeUnfoldings(reads::add, allDefinitions = true) {
            assertTrue(equal(left, right))
            assertFalse(equal(left, project(expensive(100_001), no)))
        }
        assertTrue(read in reads)
        assertFalse(slow in reads)
        assertFailsWith<CoreKernelException> { equal(left, project(compactNat(0), yes)) }
    }

    @Test fun convertibleReceiversKeepALargeSelectedValueSuspended() {
        val shared = expensive(100_000)
        val alias = LymTerm.Lam(bool, bound(0)).app(yes)
        assertTrue(equal(project(yes, shared), project(alias, shared)))
    }

    @Test fun blockedAndSealedProjectionsAreNotConstructorReductions() {
        val boxType = LymTerm.Const(box)
        val scope = CoreContext.empty.extend("x", boxType).extend("y", boxType)
        val accessor = LymTerm.Const(read)
        assertFalse(equal(accessor.app(bound(0)), accessor.app(bound(1)), scope))
        assertFalse(equal(accessor.app(bound(0)), project(yes, yes), scope))

        val left = project(no, yes)
        val right = project(yes, yes)
        assertTrue(equal(left, right))
        kernel.finishModule(listOf(read), emptyList(), emptySequence())
        assertFalse(equal(left, right))
    }
}
