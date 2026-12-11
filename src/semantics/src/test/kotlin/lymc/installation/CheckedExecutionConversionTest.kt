package lymc.installation

import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.lccInductive
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.prop
import lymc.core.type
import lymc.core.universeParam
import lymc.sir.SirFunction
import lymc.sir.SirValue

class CheckedExecutionConversionTest {
    @Test fun conversionBindsTheActualEntriesAndPreservesTheirParameterPhases() {
        val data = LymTerm.Const(LName("fixture.Data"))
        val value = LymTerm.Const(data.name.child("one"))
        val original = LName("fixture.original")
        val implementation = LName("fixture.implementation")
        val other = LName("fixture.other")
        val ghost = LName("fixture.ghost")
        val valid = LName("fixture.valid")
        val wrongTarget = LName("fixture.wrongTarget")
        val wrongPhase = LName("fixture.wrongPhase")
        val carriesProof = LName("fixture.carriesProof")
        val eraseProof = LName("fixture.eraseProof")
        val premise = LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))
        val rank = universeParam(0)
        val eqType = lccTerm { pi("A", LymTerm.Sort(rank)) { pi("left", "A".v) { pi("right", "A".v) { prop } } } }
        val module = ModuleInstallation().install("fixture") {
            inductive(lccInductive(data.name.value, type(0)) { constructor(value.name.value, data) })
            inductive(lccInductive(CorePrelude.EQ.value, eqType, parameterCount = 1, universeParameters = listOf(0)) {
                constructor(CorePrelude.EQ_REFL.value, pi("A", LymTerm.Sort(rank)) {
                    pi("value", "A".v) { const(CorePrelude.EQ, rank)("A".v, "value".v, "value".v) }
                })
            })
            for (name in listOf(original, implementation, other, ghost)) {
                val sir = SirFunction(name, emptyList(), listOf(data), data, SirValue.Constructor(data.name, value.name), 0,
                    ghostParameters = if (name == ghost) listOf(0) else emptyList())
                program(sir, UncheckedDeclaration(name, LymTerm.Pi(data, data), LymTerm.Lam(data, value)))
            }
            for ((certificate, target) in listOf(valid to implementation, wrongTarget to other, wrongPhase to ghost)) {
                fun application(name: LName) = LymTerm.App(LymTerm.Const(name), bound(0))
                val statement = CorePrelude.eqType(data, application(original), application(target), level(1))
                theorem(UncheckedDeclaration(certificate, LymTerm.Pi(data, statement),
                    LymTerm.Lam(data, CorePrelude.eqRefl(data, value, level(1)))))
            }
            val body = SirValue.Constructor(data.name, value.name)
            program(SirFunction(carriesProof, emptyList(), listOf(data, premise), data, body, 0),
                UncheckedDeclaration(carriesProof, LymTerm.Pi(data, LymTerm.Pi(premise, data)),
                    LymTerm.Lam(data, LymTerm.Lam(premise, value))))
            val applied = applyConstant(carriesProof, emptyList(), listOf(bound(1), bound(0)))
            val retained = applyConstant(implementation, emptyList(), listOf(bound(1)))
            val equality = CorePrelude.eqType(data, applied, retained, level(1))
            theorem(UncheckedDeclaration(eraseProof, LymTerm.Pi(data, LymTerm.Pi(premise, equality)),
                LymTerm.Lam(data, LymTerm.Lam(premise, CorePrelude.eqRefl(data, value, level(1))))))
        }
        assertEquals(implementation, module.checkExecutionConversion(original, implementation, valid).implementation.name)
        assertContains(assertFailsWith<CoreKernelException> {
            module.checkExecutionConversion(original, implementation, wrongTarget)
        }.message.orEmpty(), "must equate the selected entries")
        assertContains(assertFailsWith<CoreKernelException> {
            module.checkExecutionConversion(original, ghost, wrongPhase)
        }.message.orEmpty(), "changes the runtime phase")
        assertEquals(implementation,
            module.checkExecutionConversion(carriesProof, implementation, eraseProof, setOf(1)).implementation.name)
        assertContains(assertFailsWith<CoreKernelException> {
            module.checkExecutionConversion(carriesProof, implementation, eraseProof, setOf(0))
        }.message.orEmpty(), "cannot erase data parameter")
    }
}
