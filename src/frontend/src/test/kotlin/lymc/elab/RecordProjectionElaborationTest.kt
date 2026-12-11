package lymc.elab

import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.level
import lymc.frontend.SourceFile
import lymc.sir.EffectCallSignature
import lymc.sir.EffectCore
import lymc.sir.RecordFieldBinding
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class RecordProjectionElaborationTest {
    @Test fun retainsPrivateWorkInTheUniverseRequiredByItsActualReply() {
        val source = parseLogic(SourceFile("PrivateWork.lym", """
            public inductive class Tag: Type { case mark: Tag }
            private inductive class Work(carrier: Type, stamp: Tag): Type 1
            public fun entry(input: Tag): Tag #nothrow = {
                val work = Work(Tag, input)
                return work.stamp
            }
        """.trimIndent()))
        val elaborator = SourceElaborator(source)
        val kernel = LymKernel.create()
        val (tagName, work) = source.declarations.take(2).map { declaration ->
            val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(family.inductive)
            family.inductive.name
        }
        val tag = LymTerm.Const(tagName)
        val workType = LymTerm.Const(work)
        val field = work.child("stamp")
        val accessor = RecordFieldBinding(work, field, field.child("\$accessor"))
        kernel.checkDeclaration(UncheckedDeclaration(accessor.accessor, LymTerm.Pi(workType, tag),
            LymTerm.Lam(workType, LymTerm.Proj(work, "stamp", bound(0)))))
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(source.declarations.last(), kernel,
            { null }, { accessor.takeIf { binding -> binding.projection == it } }))

        assertEquals(tag, candidate.sir.returnType)
        val evaluation = assertIs<SirEffectTerminator.Evaluate>(candidate.sir.blocks.first().end)
        assertEquals(workType, evaluation.result)
        tailrec fun head(term: LymTerm): LymTerm = if (term is LymTerm.App) head(term.function) else term
        val signature = (candidate.definition.type as LymTerm.Pi).codomain as LymTerm.Pi
        val returned = signature.codomain as LymTerm.Pi
        assertEquals(LymTerm.Const(EffectCore.computation, listOf(level(1))), head(returned.codomain))
        val body = (candidate.definition.value as LymTerm.Lam).body as LymTerm.Lam
        val computation = body.body as LymTerm.Lam
        val bind = assertIs<LymTerm.App>(computation.body)
        assertEquals(LymTerm.Const(EffectCore.bind, listOf(level(1))), head(bind))
        assertEquals(workType, assertIs<LymTerm.Lam>(bind.argument).domain)
    }

    @Test fun projectsTheSelectedFieldFromTheEvaluatedReceiver() {
        val source = parseLogic(SourceFile("RecordProjection.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public inductive class Fields(left: Tag, right: Tag)
            public fun entry(input: Tag): Tag #nothrow = fetch(input).right
        """.trimIndent()))
        val worker = LName("workers.fetch")
        val elaborator = SourceElaborator(source, mapOf("fetch" to listOf(LogicNameBinding(worker))))
        val kernel = LymKernel.create()
        for (declaration in source.declarations.take(2)) {
            val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(family.inductive)
        }
        val tag = LymTerm.Const(LName("Tag"))
        val record = LName("Fields")
        val receiverType = LymTerm.Const(record)
        val field = record.child("right")
        val accessor = RecordFieldBinding(record, field, field.child("\$accessor"))
        kernel.checkDeclaration(UncheckedDeclaration(accessor.accessor, LymTerm.Pi(receiverType, tag),
            LymTerm.Lam(receiverType, LymTerm.Proj(record, "right", bound(0)))))
        val signature = EffectCallSignature(worker, listOf(tag), receiverType, LymTerm.Const(worker),
            LymTerm.Const(LName("lym.program.computation.PublishedCode.owner")))
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(source.declarations.last(), kernel,
            { null }, { accessor.takeIf { binding -> binding.projection == it } },
            effectCall = { signature.takeIf { target -> target.name == it } }))

        val body = candidate.sir.blocks
        assertEquals(3, body.size)
        assertEquals(worker, assertIs<SirEffectTerminator.Invoke>(body[0].end).target)
        val projection = assertIs<SirValue.Projection>(assertIs<SirEffectTerminator.Evaluate>(body[1].end).value)
        assertEquals(accessor, projection.field)
        assertEquals(SirValue.Local(3), projection.receiver)
        assertEquals(SirValue.Local(4), assertIs<SirEffectTerminator.Return>(body[2].end).value)
    }
}
