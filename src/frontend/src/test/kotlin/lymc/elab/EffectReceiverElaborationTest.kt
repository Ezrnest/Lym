package lymc.elab

import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.frontend.SourceFile
import lymc.sir.EffectCallSignature
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class EffectReceiverElaborationTest {
    @Test fun resolvesTheEffectMemberOfAnEvaluatedFactoryResult() {
        val source = parseLogic(SourceFile("EffectReceiver.lym", """
            public inductive class Input: Type { case ready: Input }
            public inductive class View: Type { case ready: View }
            public fun source(input: Input): Input #total = input
            public fun entry(input: Input): View #nothrow = source(input).traversal()
        """.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source)
        val (input, view, factory, entry) = source.declarations
        for (declaration in listOf(input, view)) {
            val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(family.inductive)
        }
        val sourceFactory = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(factory, kernel, { null }, { null }))
        kernel.checkDeclaration(sourceFactory.definition)
        val inputType = LymTerm.Const(LName("Input"))
        val viewType = LymTerm.Const(LName("View"))
        val traversal = inputType.name.child("traversal")
        val signature = EffectCallSignature(traversal, listOf(inputType), viewType, LymTerm.Const(traversal),
            LymTerm.Const(LName("lym.program.computation.PublishedCode.owner")))
        val worker = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(entry, kernel,
            { sourceFactory.sir.callSignature.takeIf { _ -> it == sourceFactory.definition.name } }, { null },
            knowsNominalClass = { it == inputType.name },
            effectNominalMember = { owner, member -> signature.takeIf { owner.child(member) == traversal } }))

        val steps = worker.sir.blocks.map { it.end }
        val evaluated = assertIs<SirValue.Call>(assertIs<SirEffectTerminator.Evaluate>(steps[0]).value)
        assertEquals(sourceFactory.definition.name, evaluated.name)
        val called = assertIs<SirEffectTerminator.Invoke>(steps[1])
        assertEquals(traversal, called.target)
        assertEquals(listOf(SirValue.Local(3)), called.arguments)
        assertIs<SirEffectTerminator.Return>(steps[2])
        assertEquals(3, steps.size)
    }
}
