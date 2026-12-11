package lymc.installation

import java.math.BigInteger
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.bound
import lymc.core.type
import lymc.sir.SirFunction
import lymc.sir.SirSourcePoint
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull

class IndexValueSourcesTest {
    @Test fun aClosedNeutralIndexDoesNotSupplyData() {
        val name = LName("m.read")
        val unknown = LName("m.unknown")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val use = SirValue.IndexUse(0, "n", SirSourcePoint("Read.lymx", 3, 38))
        val sir = SirFunction(name, emptyList(), listOf(nat), nat, use, 1)
        val installed = ModuleInstallation().install("m", explicitAxioms = setOf(unknown)) {
            inductive(UncheckedInductive(nat.name, type(0), listOf(
                UncheckedConstructor(nat.name.child("Zero"), nat),
                UncheckedConstructor(nat.name.child("Succ"), LymTerm.Pi(nat, nat)),
            )))
            bindNaturalLiterals()
            define(UncheckedDeclaration(unknown, nat, null, trusted = true))
            program(sir, UncheckedDeclaration(name, LymTerm.Pi(nat, nat), LymTerm.Lam(nat, bound(0))))
        }
        val definition = assertNotNull(installed.programOf(name))
        val missing = assertFailsWith<CoreKernelException> { definition.prepare() }
        assertContains(missing.message.orEmpty(), "Read.lymx:3:38")
        val neutral = assertFailsWith<CoreKernelException> { definition.specialize(emptyList(), listOf(LymTerm.Const(unknown))) }
        assertEquals(missing.message, neutral.message)
        val known = definition.specialize(emptyList(), listOf(CorePrelude.natLiteral(BigInteger.TWO)))
        assertEquals(RuntimeIndex.Constant(RuntimeConstant.Natural(BigInteger.TWO)), known.function.runtimeIndex(use))
    }
}
