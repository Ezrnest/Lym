package lymc.core

import kotlin.test.*

class LymKernelWhnfSharingTest {
    @Test fun unfoldingPathsPreserveBranchMembershipAndDetectCyclesAtDepth() {
        val names = List(128) { LName("Unfolding.$it") }
        val path = names.fold(UnfoldingGuard.empty, UnfoldingGuard::enter)
        val reverse = names.reversed().fold(UnfoldingGuard.empty, UnfoldingGuard::enter)
        assertEquals(path, reverse)
        assertEquals(path.hashCode(), reverse.hashCode())
        val left = path.enter(LName("Aa"))
        val right = path.enter(LName("BB"))
        assertEquals(left.hashCode(), right.hashCode())
        assertNotEquals(left, right)
        assertFalse(LName("Aa") in right)
        assertFalse(LName("BB") in path)
        assertFailsWith<CoreKernelException> { left.enter(names.first()) }
        assertEquals(left.enter(LName("BB")), right.enter(LName("Aa")))
    }

    private val duplicate = LName("WhnfSharing.duplicate")
    private val bool = CorePrelude.boolType()

    private fun branch(yes: LymTerm, no: LymTerm, target: LymTerm): LymTerm =
        LymTerm.Const(CorePrelude.BOOL.child("rec"), listOf(CoreLevel.Fixed(1))).apps(listOf(
            LymTerm.Lam("flag", bool, bool), yes, no, target,
        ))

    private fun kernel(): LymKernel = kernelWithTestData().also {
        // Repeated occurrences are the same closed argument after beta substitution.
        val parameter = LymTerm.BVar(0, "value")
        it.checkDeclaration(UncheckedDeclaration(duplicate, LymTerm.Pi("value", bool, bool),
            LymTerm.Lam("value", bool, branch(parameter, parameter, parameter))))
    }

    private fun nested(depth: Int, base: LymTerm): LymTerm =
        (0 until depth).fold(base) { value, _ -> LymTerm.Const(duplicate).app(value) }

    @Test fun consecutiveLetsShareLiftsButKeepTheirOwnScope() {
        val kernel = kernel()
        val fn = LymTerm.Pi(bool, bool)
        val merge = LymTerm.Pi(fn, LymTerm.Pi(fn, fn))
        val scope = CoreContext.empty.extend("combine", merge).extend("outside", bool)
        val value = LymTerm.Const(duplicate).app(bound(0))
        val body = LymTerm.Let("left", fn, LymTerm.Lam(bool, bound(1)),
            LymTerm.Let("right", fn, LymTerm.Lam(bool, bound(2)), bound(4).app(bound(1)).app(bound(0))))
        val application = LymTerm.Lam(bool, body).app(value)
        kernel.checkTerm(scope, application, fn)
        val head = kernel.whnf(scope, application).applicationSpine()
        val left = (head.arguments[0] as LymTerm.Lam).body
        val right = (head.arguments[1] as LymTerm.Lam).body
        assertEquals(value.weaken(1), left)
        assertSame(left, right)
        assertEquals(bound(1), head.head)
    }

    @Test fun openApplicationsRespectEveryOperandAndTheActiveDefinitionScope() {
        val kernel = kernel()
        val select = LName("WhnfSharing.select")
        val tag = LName("WhnfSharing.tag")
        val alias = LName("WhnfSharing.alias")
        kernel.checkDeclaration(UncheckedDeclaration(tag, LymTerm.Pi(bool, bool), LymTerm.Lam(bool, bound(0)),
            transparency = CoreTransparency.OPAQUE))
        val fn = LymTerm.Pi(bool, bool)
        kernel.checkDeclaration(UncheckedDeclaration(select, LymTerm.Pi(fn, LymTerm.Pi(bool, bool)),
            LymTerm.Lam(fn, LymTerm.Lam(bool, LymTerm.Const(tag).app(bound(1).app(bound(0)))))))
        kernel.checkDeclaration(UncheckedDeclaration(alias, fn, LymTerm.Lam(bool, LymTerm.Const(tag).app(bound(0)))))
        val local = CoreContext.empty.extend("x", bool)
        val extended = local.extend("y", bool)
        fun applied(index: Int) = LymTerm.Const(alias).app(bound(index))
        fun tagged(index: Int) = LymTerm.Const(tag).app(bound(index))
        assertEquals(tagged(0), kernel.whnf(local, applied(0)))
        assertEquals(tagged(1), kernel.whnf(extended, applied(1)))
        assertEquals(tagged(0), kernel.whnf(extended, applied(0)))
        assertFalse(kernel.isDefEq(extended, applied(1), applied(0)))
        fun read(index: Int) = LymTerm.Const(select).app(LymTerm.Lam(bool, bound(index))).app(bound(0))
        assertTrue(kernel.isDefEq(extended, tagged(1), read(2)))
        assertFalse(kernel.isDefEq(extended, tagged(1), read(0)))
        val equations = mutableSetOf<LName>()
        kernel.observeUnfoldings(equations::add, allDefinitions = true) {
            assertEquals(tagged(1), kernel.whnf(extended, applied(1)))
        }
        assertEquals(setOf(alias), equations)
        kernel.finishModule(listOf(alias), emptyList(), emptySequence())
        assertEquals(applied(0), kernel.whnf(local, applied(0)))
        assertFalse(kernel.isDefEq(extended, applied(1), tagged(1)))
    }

    @Test fun nestedRepeatedTargetsNormalizeToTheOriginalValue() {
        val depth = 12
        for (base in listOf(CorePrelude.trueValue(), CorePrelude.falseValue())) {
            val kernel = kernel()
            val term = nested(depth, base)
            assertEquals(base, kernel.whnf(CoreContext.empty, term))
            kernel.checkTerm(CoreContext.empty, term, bool)
            assertEquals(base, kernel.normalize(CoreContext.empty, bool, term))
        }
    }

    @Test fun smallBetaStepsKeepTheRecursiveCallSharedBetweenTargetAndSelectedBranch() {
        val kernel = kernelWithTestData()
        val call = bound(1).app(bound(0))
        val repeatCall = LymTerm.Lam("f", LymTerm.Pi(bool, bool),
            LymTerm.Lam("x", bool, branch(call, call, call)))
        var chain: LymTerm = LymTerm.Lam("x", bool, bound(0))
        repeat(24) { chain = repeatCall.app(chain) }
        val yes = CorePrelude.trueValue()
        val no = CorePrelude.falseValue()
        for ((base, opposite) in listOf(yes to no, no to yes)) {
            val term = chain.app(base)
            // Rebuilding each copy of f(x) independently would double the work at each level.
            val result = kernel.typeQueries().withNormalizationBudget(2048, 2048) {
                kernel.whnf(CoreContext.empty, term)
            }
            assertEquals(base, result)
            kernel.checkTerm(CoreContext.empty, term, bool)
            assertFalse(kernel.isDefEq(CoreContext.empty, bool, term, opposite))
        }
    }

    @Test fun openTermsKeepTheirLocalTypingContextAndDoNotLeakCompletedHeadsBetweenQueries() {
        val kernel = kernel()
        val argument = LymTerm.BVar(0, "argument")
        val term = nested(3, argument)
        val booleanContext = CoreContext.empty.extend("argument", bool)
        kernel.checkTerm(booleanContext, term, bool)
        assertEquals(branch(argument, argument, argument), kernel.whnf(booleanContext, LymTerm.Const(duplicate).app(argument)))
        val naturalContext = CoreContext.empty.extend("argument", LymTerm.Const(CorePrelude.NAT))
        assertFailsWith<CoreKernelException> { kernel.checkTerm(naturalContext, term, bool) }
        kernel.checkTerm(booleanContext, term, bool)
    }

    @Test fun aFailedContinuationStillChecksItsUniverseGuardAfterSuccessfulSubtargets() {
        val kernel = kernel()
        val invalid = LymTerm.Const(duplicate, listOf(CoreLevel.Fixed(1))).app(CorePrelude.trueValue())
        val term = branch(invalid, CorePrelude.falseValue(), nested(4, CorePrelude.trueValue()))
        repeat(2) {
            val error = assertFailsWith<CoreKernelException> { kernel.whnf(CoreContext.empty, term) }
            assertTrue("expects 0 universe argument(s), found 1" in error.message.orEmpty(), error.message)
        }
        assertEquals(CorePrelude.falseValue(), kernel.whnf(CoreContext.empty, nested(4, CorePrelude.falseValue())))
    }

    @Test fun recursionGuardStillRejectsUncheckedSelfReferencesBeforeTheyEnterTheEnvironment() {
        val kernel = kernel()
        val name = LName("WhnfSharing.self")
        repeat(2) {
            assertFailsWith<CoreKernelException> {
                kernel.checkDeclaration(UncheckedDeclaration(name, bool, LymTerm.Const(name)))
            }
            assertNull(kernel.environment.lookup(name))
        }
        assertFailsWith<CoreKernelException> { kernel.whnf(CoreContext.empty, LymTerm.Const(name)) }
    }
}
