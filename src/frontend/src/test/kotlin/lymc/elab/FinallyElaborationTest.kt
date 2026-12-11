package lymc.elab

import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.frontend.SourceFile
import lymc.sir.EffectCallSignature
import lymc.sir.EffectCore
import lymc.sir.ExceptionAncestry
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import lymc.sir.effectTargets
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class FinallyElaborationTest {
    private val tag = LymTerm.Const(LName("Tag"))
    private val other = LymTerm.Const(LName("Other"))
    private val failure = LymTerm.Const(LName("Failure"))
    private val body = LName("workers.body")
    private val cleanup = LName("workers.cleanup")

    @Test
    fun cleanupKeepsTheProtectedValueWithOrWithoutAnAuthoredCatch() {
        for (handler in listOf("", "catch { case caught: Failure => input }")) {
            val program = elaborate(source("try { runBody(input) } $handler finally { clean(input) }"))
            assertEquals(if (handler.isEmpty()) null else failure, program.sir.errorType)
            assertEquals(listOf(body, cleanup), effectTargets(program.sir.blocks))
            val operation = assertIs<SirEffectTerminator.Cleanup>(program.sir.blocks.first().end)
            assertEquals(tag, operation.protectedResult)
            assertEquals(other, operation.cleanupResult)
            assertEquals(1, assertNotNull(operation.next).target)
            val clean = assertIs<SirEffectTerminator.Invoke>(operation.cleanup.blocks.first().end)
            assertEquals(cleanup, clean.target)
            assertEquals(listOf(SirValue.Local(2)), clean.arguments)
            assertEquals(SirValue.Local(5),
                assertIs<SirEffectTerminator.Return>(program.sir.blocks.last().end).value)
        }
    }

    @Test
    fun anAlwaysThrowingCleanupUsesTheEnclosingResultTypeWithoutChangingTheProtectedType() {
        val program = elaborate(source("try { alternate } finally { throw issue }"))
        val statement = elaborate(source("{ try { alternate } finally { throw issue }; input }"))
        assertEquals(program.definition, statement.definition)
        val operation = assertIs<SirEffectTerminator.Cleanup>(program.sir.blocks.single().end)
        assertEquals(other, operation.protectedResult)
        assertNull(operation.cleanupResult)
        assertNull(operation.next)
        assertEquals(SirValue.Local(3), assertIs<SirEffectTerminator.Return>(operation.protected.blocks.single().end).value)
        assertEquals(SirValue.Local(4), assertIs<SirEffectTerminator.Raise>(operation.cleanup.blocks.single().end).value)

        val worker = generateSequence(assertNotNull(program.definition.value)) { (it as? LymTerm.Lam)?.body }.last()
        val application = arguments(worker, EffectCore.continueAfterCleanupWith)
        assertEquals(listOf(other, tag, tag), application.subList(2, 5))
        val cleanup = assertIs<LymTerm.Lam>(application[6])
        val resume = assertIs<LymTerm.Lam>(application[7])
        assertEquals(resume.domain, cleanup.domain)
        assertEquals(listOf(failure, other), arguments(resume.domain, EffectCore.exit))
        val reply = assertIs<LymTerm.Lam>(resume.body)
        assertEquals(tag, reply.domain)
        assertEquals(bound(0), arguments(reply.body, EffectCore.done).last())
    }

    @Test
    fun cleanupCannotUseALocalFromTheProtectedRegion() {
        val input = source("try { val inside = input; inside } finally { clean(inside) }")
        val diagnostic = assertFailsWith<LogicDiagnostic> { elaborate(input) }
        assertEquals(input.text.lastIndexOf("inside"), diagnostic.span.start.offset, diagnostic.message)
    }

    private fun source(expression: String) = SourceFile("Finally.lym", """
        public inductive class Tag: Type { case mark: Tag }
        public inductive class Other: Type { case mark: Other }
        public inductive class Failure: Type { case stop: Failure }
        public fun entry(input: Tag, alternate: Other, issue: Failure): Tag = $expression
    """.trimIndent())

    private fun elaborate(input: SourceFile): DeclarationCandidate.EffectProgram {
        val source = parseLogic(input)
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, mapOf(
            "runBody" to listOf(LogicNameBinding(body)),
            "clean" to listOf(LogicNameBinding(cleanup)),
        ))
        for (declaration in source.declarations.dropLast(1)) {
            val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(family.inductive)
        }
        val owner = LymTerm.Const(LName("lym.program.computation.PublishedCode.owner"))
        val workers = mapOf(
            body to EffectCallSignature(body, listOf(tag), tag, LymTerm.Const(body), owner),
            cleanup to EffectCallSignature(cleanup, listOf(tag), other, LymTerm.Const(cleanup), owner),
        )
        return assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(source.declarations.last(), kernel,
            checkedCallable = { null }, checkedAccessor = { null }, effectCall = workers::get,
            exceptionClass = { if (it == failure.name) ExceptionAncestry.EXCEPTION else null },
        ))
    }

    private fun arguments(term: LymTerm, callee: LName): List<LymTerm> {
        var head = term
        val arguments = mutableListOf<LymTerm>()
        while (head is LymTerm.App) {
            arguments += head.argument
            head = head.function
        }
        assertEquals(callee, assertIs<LymTerm.Const>(head).name)
        return arguments.asReversed()
    }
}
