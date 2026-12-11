package lymc.core

import java.math.BigInteger
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertSame

class LymKernelImmutableSnapshotTest {
    @Test
    fun aConstantDoesNotRetainCallerOwnedUniverseArguments() {
        val kernel = LymKernel.create()
        val universe = CoreLevel.Param(0)
        val parameters = mutableListOf(0)
        val declaration = LName("ImmutableSnapshot.sort")
        kernel.checkDeclaration(
            UncheckedDeclaration(
                declaration,
                LymTerm.Sort(CoreLevel.Succ(universe)),
                LymTerm.Sort(universe),
                universeParameters = parameters,
            ),
        )
        parameters[0] = 1
        val arguments = mutableListOf<CoreLevel>(CoreLevel.Fixed(0))
        val constant = LymTerm.Const(declaration, arguments)
        val type = LymTerm.Sort(CoreLevel.Fixed(1))
        val alias = LName("ImmutableSnapshot.alias")
        kernel.checkDeclaration(UncheckedDeclaration(alias, type, constant))
        arguments[0] = CoreLevel.Fixed(1)

        val caller = kernel.copy()
        val aliasTerm = LymTerm.Const(alias)
        caller.checkTerm(CoreContext.empty, aliasTerm, type)
        val reduced = caller.whnf(CoreContext.empty, aliasTerm)
        assertEquals(LymTerm.Sort(CoreLevel.Fixed(0)), reduced)
        caller.checkTerm(CoreContext.empty, reduced, type)
        assertReadOnly(constant.levels)
        assertReadOnly(assertNotNull(kernel.environment.lookup(declaration)).universeParameters)
    }

    @Test
    fun checkedRecursorAndConstructorCollectionsAreReadOnlyAcrossKernelCopies() {
        val kernel = LymKernel.create().apply { installTestBooleanFamily() }
        val choice = LName("ImmutableSnapshot.Choice")
        val left = choice.child("left")
        val right = choice.child("right")
        val type = LymTerm.Const(choice)
        val constructors = mutableListOf(UncheckedConstructor(left, type), UncheckedConstructor(right, type))
        val unchecked = UncheckedInductive(choice, LymTerm.Sort(CoreLevel.Fixed(1)), constructors)
        constructors.clear()
        kernel.checkInductive(unchecked)

        val checked = assertNotNull(kernel.environment.lookupInductive(choice))
        val recursor = checked.recursor
        assertReadOnly(checked.constructors)
        assertReadOnly(recursor.constructorCases)
        assertReadOnly(recursor.blockInductiveNames)

        val caller = kernel.copy()
        assertSame(recursor, caller.environment.lookupRecursorForInductive(choice))
        val bool = CorePrelude.boolType()
        val application = LymTerm.Const(recursor.recursorName, listOf(CoreLevel.Fixed(1))).apps(
            listOf(LymTerm.Lam(type, bool), CorePrelude.falseValue(), CorePrelude.trueValue(), LymTerm.Const(right)),
        )
        caller.checkTerm(CoreContext.empty, application, bool)
        assertEquals(CorePrelude.trueValue(), caller.whnf(CoreContext.empty, application))
    }

    @Test
    fun checkedModuleEvidenceKeepsItsAxiomList() {
        val kernel = LymKernel.create()
        val name = "ImmutableSnapshot.assumption"
        val evidence = kernel.checkModule(
            LymCoreModule(listOf(LymCoreItem.Declaration(lccTrustedAxiom(name, prop())))),
        )
        assertReadOnly(evidence.trustedAxioms)
        assertEquals(listOf(name), evidence.trustedAxioms)
    }

    @Test
    fun integerLiteralEqualityCannotBeOverriddenByAHostSubclass() {
        val kernel = kernelWithInt()
        val hostInteger = object : BigInteger("1") {
            override fun equals(other: Any?): Boolean = true
            override fun toShort(): Short = 1
            override fun toByte(): Byte = 1
        }
        val one = LymTerm.Literal(CoreLiteral.IntValue(hostInteger))
        val two = LymTerm.Literal(CoreLiteral.IntValue(BigInteger.TWO))
        assertFalse(kernel.isDefEq(CoreContext.empty, CorePrelude.intType(), one, two))
    }

    private fun <T> assertReadOnly(values: List<T>) {
        assertFailsWith<UnsupportedOperationException> { (values as MutableList<T>).removeAt(0) }
    }
}
