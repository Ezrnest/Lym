package lymc.erasure

import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.bound
import lymc.core.level
import lymc.core.prop
import lymc.core.type
import lymc.installation.ModuleInstallation
import lymc.installation.InstallationTransaction
import lymc.mir.MirDataType
import lymc.mir.MirValue
import lymc.mir.MirVariant
import lymc.mir.MirVariantConstructor
import lymc.sir.SirFunction
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull

class LowerToMirTest {
    @Test fun genericForwardingRetainsThePrivateCalleeAndTheRuntimeSlot() {
        val keep = LName("m.keep")
        val forward = LName("m.forward")
        val tag = LName("m.Tag")
        val tagType = LymTerm.Const(tag)
        val truth = LymTerm.Const(LName("m.Truth"))
        val universe = CoreLevel.Param(3)
        val domains = listOf(LymTerm.Sort(universe), truth, bound(1))
        val resultType = bound(2)
        fun apply(name: LName): LymTerm {
            val target: LymTerm = LymTerm.Const(name, listOf(universe))
            return listOf(bound(2), bound(1), bound(0)).fold(target, LymTerm::App)
        }
        fun InstallationTransaction.publish(name: LName, value: SirValue, body: LymTerm, exported: Boolean) {
            val levels = listOf(universe.id)
            val sir = SirFunction(name, levels, domains, resultType, value, genericParameterCount = 1)
            val definition = UncheckedDeclaration(name, domains.foldRight(resultType, LymTerm::Pi),
                domains.foldRight(body, LymTerm::Lam), universeParameters = levels)
            program(sir, definition, exported = exported)
        }
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag, type(0), listOf(UncheckedConstructor(tag.child("tag"), tagType))))
            inductive(UncheckedInductive(truth.name, prop(), listOf(UncheckedConstructor(truth.name.child("intro"), truth))))
            publish(keep, SirValue.Local(2), bound(0), exported = false)
            val call = SirValue.Call(keep, listOf(universe), listOf(bound(2)), listOf(SirValue.Proof(bound(1)), SirValue.Local(2)))
            publish(forward, call,
                apply(keep), exported = true)
        }

        assertNull(installed.programOf(keep))
        val entry = checkNotNull(installed.programOf(forward)).specialize(listOf(level(1)), listOf(tagType))
        val mir = lowerToMir(entry)
        assertEquals(listOf(forward.value, keep.value), mir.functions.map { it.name })
        val tagLayout = MirDataType(tag.value, MirVariant(listOf(MirVariantConstructor(tag.child("tag").value, emptyList()))))
        for (function in mir.functions) {
            assertEquals(listOf(tagLayout), function.ordinaryParameterTypes)
            assertEquals(tagLayout, function.returnType)
        }
        val call = assertIs<MirValue.Call>(mir.functions[0].returnExpression)
        assertEquals(1, call.target)
        assertEquals(listOf(MirValue.Parameter(0)), call.arguments)
        assertEquals(MirValue.Parameter(0), mir.functions[1].returnExpression)
    }
}
