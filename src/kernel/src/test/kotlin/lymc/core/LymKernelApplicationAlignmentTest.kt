package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class LymKernelApplicationAlignmentTest {
    private val bool = CorePrelude.boolType()
    private val identity = LName("ApplicationAlignment.identity")
    private val wrapper = LName("ApplicationAlignment.wrapper")

    private fun kernel(): LymKernel = kernelWithTestData().also {
        val function = LymTerm.Pi("value", bool, bool)
        it.checkDeclaration(UncheckedDeclaration(identity, function, LymTerm.Lam("value", bool, LymTerm.BVar(0))))
        it.checkDeclaration(UncheckedDeclaration(wrapper, function, LymTerm.Const(identity)))
    }

    @Test fun nestedTransparentArgumentsConvertAndDistinctValuesRemainDistinct() {
        val kernel = kernel()
        val context = CoreContext.empty.extend("value", bool)
        val bound = LymTerm.BVar(0)
        val head = LymTerm.Const(identity)
        val left = head.app(head.app(bound))
        val right = head.app(LymTerm.Const(wrapper).app(bound))
        assertTrue(kernel.isDefEq(context, left, right))
        assertFalse(kernel.isDefEq(context, left, head.app(CorePrelude.falseValue())))
    }

    @Test fun indexedFamilyComparesTransparentIndicesAndDistinguishesDifferentValues() {
        val family = LName("ApplicationAlignment.Indexed")
        val kernel = kernel()
        kernel.checkInductive(
            lccInductive(family.value, lccTerm { pi("index", bool) { type(0) } }) {
                constructor(family.child("atTrue").value, LymTerm.Const(family).app(CorePrelude.trueValue()))
            },
        )
        val context = CoreContext.empty.extend("value", bool)
        val value = LymTerm.BVar(0)
        val head = LymTerm.Const(family)
        val identityHead = LymTerm.Const(identity)
        val left = head.app(identityHead.app(identityHead.app(value)))
        val right = head.app(identityHead.app(LymTerm.Const(wrapper).app(value)))

        assertTrue(kernel.isDefEq(context, left, right))
        assertFalse(kernel.isDefEq(context, left, head.app(identityHead.app(CorePrelude.falseValue()))))
    }

    @Test fun congruenceSpecializesParametersWhenAPreviousArgumentRevealsAnotherFunction() {
        val kernel = kernel()
        val type = LymTerm.Sort(CoreLevel.Fixed(1))
        val smallIdentity = LymTerm.Pi("A", type, LymTerm.Pi("x", LymTerm.BVar(0), LymTerm.BVar(1)))
        val implementation = LymTerm.Lam("A", type, LymTerm.Lam("x", LymTerm.BVar(0), LymTerm.BVar(0)))
        val higherIdentity = LName("ApplicationAlignment.higherIdentity")
        val larger = LymTerm.Sort(CoreLevel.Fixed(2))
        kernel.checkDeclaration(UncheckedDeclaration(higherIdentity,
            LymTerm.Pi("F", larger, LymTerm.Pi("f", LymTerm.BVar(0), LymTerm.BVar(1))),
            LymTerm.Lam("F", larger, LymTerm.Lam("f", LymTerm.BVar(0), LymTerm.BVar(0)))))
        val function = LymTerm.Const(higherIdentity).apps(listOf(smallIdentity, implementation, bool))
        val context = CoreContext.empty
        val wrapped = function.app(LymTerm.Const(wrapper).app(CorePrelude.trueValue()))
        assertTrue(kernel.isDefEq(context, wrapped, function.app(CorePrelude.trueValue())))
        assertFalse(kernel.isDefEq(context, wrapped, function.app(CorePrelude.falseValue())))
        assertFailsWith<CoreKernelException> { kernel.infer(context, function.app(CorePrelude.natLiteral(1))) }
    }

    @Test fun equalityCertificatesCheckCallbackArgumentsBeforeReducingTheirLocalBindings() {
        val kernel = kernel()
        val call = LName("ApplicationAlignment.call")
        val callback = LymTerm.Pi("value", bool, bool)
        kernel.checkDeclaration(UncheckedDeclaration(call, LymTerm.Pi("callback", callback, bool),
            LymTerm.Lam("callback", callback, LymTerm.BVar(0).app(CorePrelude.trueValue()))))

        val context = CoreContext.empty
        val level = CoreLevel.Fixed(1)
        val value = LymTerm.BVar(0)
        val direct = LymTerm.Const(call).app(LymTerm.Lam("value", bool, value))
        val proof = CorePrelude.eqRefl(bool, direct, level)
        fun goal(argument: LymTerm) = CorePrelude.eqType(bool, direct,
            LymTerm.Const(call).app(LymTerm.Lam("value", bool, argument)), level)

        val alias = LymTerm.Let("alias", bool, value, LymTerm.BVar(0))
        kernel.checkTerm(context, proof, goal(alias))
        assertFailsWith<CoreKernelException> { kernel.checkTerm(context, proof, goal(CorePrelude.falseValue())) }

        val illTyped = LymTerm.Let("unused", bool, CorePrelude.natLiteral(0), LymTerm.BVar(1))
        assertFailsWith<CoreKernelException> { kernel.checkTerm(context, proof, goal(illTyped)) }
    }

    @Test fun unequalApplicationsRemainUnequalInBothOrdersAfterOtherComparisons() {
        val kernel = kernel()
        val context = CoreContext.empty
        val head = LymTerm.Const(identity)
        val left = head.app(CorePrelude.trueValue())
        val right = head.app(CorePrelude.falseValue())
        val type = kernel.infer(context, left)
        kernel.infer(context, right)
        fun equal(a: LymTerm, b: LymTerm) = kernel.isDefEq(context, type, a, b)

        assertFalse(equal(left, right))
        assertFalse(equal(right, left))

        repeat(1100) {
            assertTrue(equal(head.app(CorePrelude.trueValue()), CorePrelude.trueValue()))
        }
        assertFalse(equal(right, left))
        assertFalse(equal(left, right))
    }

    @Test fun queriesUseTheCurrentContextAndRecheckAfterTheEnvironmentChanges() {
        val kernel = kernel()
        val original = CoreContext.empty.extend("first", bool)
        val sameShape = CoreContext.empty.extend("second", bool)
        val other = CoreContext.empty.extend("type", LymTerm.Sort(CoreLevel.Fixed(1)))
        val malformed = CoreContext.empty.extend("bad", CorePrelude.trueValue())
        val variable = LymTerm.BVar(0)

        assertEquals(bool, kernel.infer(original, variable))
        assertEquals(bool, kernel.infer(sameShape, variable))
        assertEquals(LymTerm.Sort(CoreLevel.Fixed(1)), kernel.infer(other, variable))
        val error = assertFailsWith<CoreKernelException> { kernel.infer(malformed, variable) }
        assertTrue("context binding 'bad' type is not well-formed" in error.message.orEmpty())

        val added = LName("ApplicationAlignment.added")
        assertFailsWith<CoreKernelException> { kernel.infer(original, LymTerm.Const(added)) }
        kernel.checkDeclaration(UncheckedDeclaration(added, bool, CorePrelude.trueValue()))
        assertEquals(bool, kernel.infer(original, LymTerm.Const(added)))
        assertEquals(bool, kernel.infer(original, variable))
    }

    @Test fun validatingAnExtensionStillChecksEveryUnverifiedAncestor() {
        val kernel = kernel()
        val type = LymTerm.Sort(CoreLevel.Fixed(1))
        val variable = LymTerm.BVar(0)
        val parent = CoreContext.empty.extend("type", type)
        assertEquals(type, kernel.infer(parent, variable))
        assertEquals(LymTerm.BVar(1), kernel.infer(parent.extend("dependent", variable), variable))

        val malformed = parent.extend("bad", CorePrelude.trueValue()).extend("value", bool)
        repeat(2) {
            val error = assertFailsWith<CoreKernelException> { kernel.infer(malformed, variable) }
            assertTrue("context binding 'bad' type is not well-formed" in error.message.orEmpty())
        }
        assertEquals(type, kernel.infer(parent, variable))
    }

    @Test fun identicalArgumentsDoNotMakeAnOverappliedTermWellTyped() {
        val kernel = kernel()
        val head = LymTerm.Const(identity)
        val argument = CorePrelude.trueValue()
        val left = head.app(argument).app(argument)
        val right = head.app(argument).app(argument)
        val error = assertFailsWith<CoreKernelException> { kernel.isDefEq(CoreContext.empty, left, right) }
        assertTrue("application" in error.message.orEmpty())
        assertTrue(kernel.isDefEq(CoreContext.empty, head.app(argument), argument))
    }

    @Test fun aFailureInANestedApplicationHeadKeepsEachRecursorArgument() {
        val kernel = kernel()
        val recursor = LymTerm.Const(CorePrelude.BOOL.child("rec"), listOf(level(1)))
        val missing = LymTerm.Const(LName("ApplicationAlignment.missing")).app(bool)
        val invalid = recursor.app(recursor.app(missing))
        val error = assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, invalid) }
        val message = error.message.orEmpty()
        assertEquals(2, message.split("motive argument 1").size - 1, message)
        assertTrue("unknown core declaration ApplicationAlignment.missing" in message, message)
    }

    @Test fun unknownConstantsAndMalformedUniverseInstancesStillFail() {
        val kernel = kernel()
        val head = LymTerm.Const(identity)
        val recursor = LymTerm.Const(CorePrelude.BOOL.child("rec"))
        val opaque = LName("ApplicationAlignment.opaque")
        kernel.checkDeclaration(UncheckedDeclaration(opaque, bool, CorePrelude.trueValue(), CoreTransparency.OPAQUE))
        val invalid = listOf(
            LymTerm.Const(LName("ApplicationAlignment.unknown")) to "unknown core declaration",
            LymTerm.Const(wrapper, listOf(CoreLevel.Fixed(1))).app(CorePrelude.trueValue()) to "expects 0 universe argument(s)",
            LymTerm.Const(opaque, listOf(CoreLevel.Fixed(1))) to "expects 0 universe argument(s)",
            recursor to "expects 1 universe argument(s)",
        )
        for ((argument, message) in invalid) {
            val error = assertFailsWith<CoreKernelException> {
                kernel.isDefEq(CoreContext.empty, head.app(argument), head.app(argument))
            }
            assertTrue(message in error.message.orEmpty(), error.message)
        }
    }
}
