package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertSame
import kotlin.test.assertTrue

class CoreDeepTermTest {
    private val step = LymTerm.Const(LName("DeepTerm.step"))
    private val value = LymTerm.Const(LName("DeepTerm.value"))
    private val depth = 65_536

    @Test
    fun scopedRewriteVisitsTheRootOnceAndPreservesBinderDepth() {
        val term = LymTerm.Let(prop(), value, LymTerm.Lam(prop(), bound(2)))
        val depths = mutableListOf<Int>()
        val result = term.rewriteScoped { part, depth ->
            depths += depth
            if (part is LymTerm.BVar) step else null
        }
        assertEquals(listOf(0, 0, 0, 1, 1, 2), depths)
        assertSame(step, ((result as LymTerm.Let).body as LymTerm.Lam).body)
    }

    @Test
    fun deepOpenApplicationsSupportShiftSubstitutionAndTelescopeInstantiation() {
        val open = spine(LymTerm.BVar(0))
        assertEquals(3, (bottom(open.shift(3)) as LymTerm.BVar).index)
        assertSame(value, bottom(open.substitute(0, value)))
        assertSame(value, bottom(open.substituteTelescope(listOf(value))))
        val closed = spine(value)
        assertSame(closed, closed.shift(1))
        assertSame(closed, closed.substitute(0, value))
    }

    @Test
    fun deepBinderBodiesPreserveDeBruijnScope() {
        var term: LymTerm = LymTerm.BVar(depth)
        repeat(depth) { term = LymTerm.Lam("bound", LymTerm.Sort(CoreLevel.Fixed(1)), term) }
        var shifted = term.shift(1)
        var substituted = term.substitute(0, value)
        repeat(depth) {
            shifted = (shifted as LymTerm.Lam).body
            substituted = (substituted as LymTerm.Lam).body
        }
        assertEquals(depth + 1, (shifted as LymTerm.BVar).index)
        assertSame(value, substituted)
    }

    @Test
    fun universeSubstitutionTraversesDeepApplicationsWithoutChangingValueScope() {
        val parameter = LymTerm.Const(LName("DeepTerm.polymorphic"), listOf(CoreLevel.Param(0)))
        var term: LymTerm = value
        repeat(depth) { term = LymTerm.App(parameter, term) }
        var replaced = term.substituteLevelParams(mapOf(0 to CoreLevel.Fixed(2)))
        repeat(depth) {
            val application = replaced as LymTerm.App
            assertEquals(listOf(CoreLevel.Fixed(2)), (application.function as LymTerm.Const).levels)
            replaced = application.argument
        }
        assertSame(value, replaced)
    }

    @Test
    fun userDefinedDeepConstructorValuesAreCheckedNormalizedAndCompared() {
        val kernel = kernelWithTestData()
        val chain = LName("DeepTerm.Chain")
        val base = chain.child("base")
        val next = chain.child("next")
        kernel.checkInductive(lccInductive(chain.value, lccTerm { type(0) }) {
            constructor(base.value, lccTerm { const(chain) })
            constructor(next.value, lccTerm { pi("previous", const(chain)) { const(chain) } })
        })
        var term: LymTerm = LymTerm.Const(base)
        repeat(depth) { term = LymTerm.App(LymTerm.Const(next), term) }
        val type = LymTerm.Const(chain)
        kernel.checkTerm(CoreContext.empty, term, type)
        val normal = kernel.normalize(CoreContext.empty, type, term)
        var cursor = normal
        repeat(depth) {
            val application = cursor as LymTerm.App
            assertEquals(next, (application.function as LymTerm.Const).name)
            cursor = application.argument
        }
        assertEquals(base, (cursor as LymTerm.Const).name)
        assertTrue(kernel.isDefEq(CoreContext.empty, type, term, normal))

        val motive = lccTerm { lam("value", const(chain)) { const(chain) } }
        val nextCase = lccTerm {
            lam("previous", const(chain)) {
                lam("result", const(chain)) { const(next)("result".v) }
            }
        }
        val folded = LymTerm.Const(chain.child("rec"), listOf(CoreLevel.Fixed(1)))
            .apps(listOf(motive, LymTerm.Const(base), nextCase, term))
        val foldedNormal = kernel.normalize(CoreContext.empty, type, folded)
        assertTrue(foldedNormal.sameStructure(normal))
        assertTrue(kernel.isDefEq(CoreContext.empty, type, folded, foldedNormal))
        kernel.checkTerm(
            CoreContext.empty,
            CorePrelude.eqRefl(type, folded, CoreLevel.Fixed(1)),
            CorePrelude.eqType(type, folded, foldedNormal, CoreLevel.Fixed(1)),
        )

        var invalid: LymTerm = LymTerm.Sort(CoreLevel.Fixed(1))
        repeat(depth) { invalid = LymTerm.App(LymTerm.Const(next), invalid) }
        assertFailsWith<CoreKernelException> { kernel.checkTerm(CoreContext.empty, invalid, type) }
    }

    @Test
    fun completedRootNormalizationsSurviveALargeSecondQuery() {
        val kernel = kernelWithTestData()
        val chain = LName("DeepTerm.SharedChain")
        val base = chain.child("base")
        val next = chain.child("next")
        val identity = chain.child("identity")
        val type = LymTerm.Const(chain)
        kernel.checkInductive(lccInductive(chain.value, lccTerm { type(0) }) {
            constructor(base.value, type)
            constructor(next.value, LymTerm.Pi(type, type))
        })
        kernel.checkDeclaration(UncheckedDeclaration(identity, LymTerm.Pi(type, type), LymTerm.Lam(type, LymTerm.BVar(0))))
        val wrap = LymTerm.Const(next)
        val delay = LymTerm.Const(identity)
        var left: LymTerm = LymTerm.Const(base)
        var right: LymTerm = LymTerm.Const(base)
        repeat(12_288) {
            left = wrap.app(delay.app(left))
            right = wrap.app(right)
        }
        val leftNormal = kernel.normalize(CoreContext.empty, type, left)
        val rightNormal = kernel.normalize(CoreContext.empty, type, right)
        assertTrue(leftNormal.sameStructure(rightNormal))
        kernel.checkTerm(
            CoreContext.empty,
            CorePrelude.eqRefl(type, left, CoreLevel.Fixed(1)),
            CorePrelude.eqType(type, left, right, CoreLevel.Fixed(1)),
        )
        assertSame(leftNormal, kernel.normalize(CoreContext.empty, type, left))
    }

    @Test
    fun structuralComparisonVisitsSharedBranchesWithoutExpandingThem() {
        val kernel = kernelWithTestData()
        val name = LName("DeepTerm.opaquePair")
        val bool = CorePrelude.boolType()
        val functionType = LymTerm.Pi(bool, LymTerm.Pi(bool, bool))
        val function = LymTerm.Lam(bool, LymTerm.Lam(bool, LymTerm.BVar(0)))
        kernel.checkDeclaration(UncheckedDeclaration(name, functionType, function, CoreTransparency.OPAQUE))

        fun dag(base: LymTerm): LymTerm {
            val head = LymTerm.Const(name)
            var term = base
            repeat(27) { term = head.app(term).app(term) }
            return term
        }

        val left = dag(CorePrelude.trueValue())
        val right = dag(CorePrelude.trueValue())
        assertTrue(left.sameStructure(right))
        assertTrue(kernel.isDefEq(CoreContext.empty, bool, left, left))
        assertTrue(kernel.isDefEq(CoreContext.empty, bool, left, right))
        assertTrue(!left.sameStructure(dag(CorePrelude.falseValue())))
    }


    private fun spine(bottom: LymTerm): LymTerm {
        var result = bottom
        repeat(depth) { result = LymTerm.App(step, result) }
        return result
    }

    private fun bottom(term: LymTerm): LymTerm {
        var current = term
        repeat(depth) { current = (current as LymTerm.App).argument }
        return current
    }
}
