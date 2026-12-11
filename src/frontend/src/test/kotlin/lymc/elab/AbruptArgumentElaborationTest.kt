package lymc.elab

import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.frontend.SourceFile
import lymc.sir.EffectCallSignature
import lymc.sir.ExceptionAncestry
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import lymc.sir.effectTargets
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class AbruptArgumentElaborationTest {
    private val failureName = LName("Failure")
    private val failure = LymTerm.Const(failureName)
    private val tag = LymTerm.Const(LName("Tag"))
    private val advance = LName("workers.advance")
    private val later = LName("workers.later")

    @Test
    fun laterArgumentSelectsTheOperatorWhileTheReachedPrefixRaises() {
        val program = elaborate(source("($throwBlock) ⋆ later(input)"))
        val direct = elaborate(source("""
            val payload = advance(original)
            throw payload
        """))
        assertEquals(direct.definition, program.definition)
        assertEquals(failure, program.sir.errorType)
        assertEquals(listOf(advance), effectTargets(program.sir.blocks))

        assertEquals(2, program.sir.blocks.size)
        val handle = assertIs<SirEffectTerminator.Handle>(program.sir.blocks.first().end)
        val prefix = handle.protected.blocks
        assertEquals(listOf(null, failure), prefix.map { it.replyType })
        val call = assertIs<SirEffectTerminator.Invoke>(prefix[0].end)
        assertEquals(advance, call.target)
        assertEquals(listOf(SirValue.Local(3)), call.arguments)
        assertEquals(1, call.next.target)
        assertEquals(SirValue.Local(4), assertIs<SirEffectTerminator.Raise>(prefix[1].end).value)
        assertEquals(SirValue.Local(2),
            assertIs<SirEffectTerminator.Return>(handle.handler.blocks.single().end).value)
    }

    @Test
    fun aThrowingOperandDoesNotBreakAnOverloadTie() {
        val input = source("($throwBlock) ⋆ later(input)", firstCandidateRight = "Tag")
        val diagnostic = assertFailsWith<LogicDiagnostic> { elaborate(input) }
        assertContains(diagnostic.message.orEmpty(), "ambiguous call to '⋆'")
    }

    @Test
    fun theLaterOperandOfAKnownCalleeStillHasItsAuthoredType() {
        val input = source("choose($throwBlock, original)")
        val diagnostic = assertFailsWith<LogicDiagnostic> { elaborate(input) }
        assertEquals(input.text.lastIndexOf("original"), diagnostic.span.start.offset, diagnostic.message)
    }

    @Test
    fun aLaterReplyCanResolveTheGenericDomainOfAnEarlierThrow() {
        val program = elaborate(source("""
            val saved = keep({
                val payload = advance(original)
                throw payload;
            }, later(input))
            saved
        """))
        val handle = assertIs<SirEffectTerminator.Handle>(program.sir.blocks.first().end)
        val prefix = handle.protected.blocks
        assertEquals(2, prefix.size)
        assertEquals(advance, assertIs<SirEffectTerminator.Invoke>(prefix[0].end).target)
        assertEquals(SirValue.Local(4), assertIs<SirEffectTerminator.Raise>(prefix[1].end).value)
        assertEquals(listOf(advance), effectTargets(program.sir.blocks))
    }

    @Test
    fun terminalHandlerRetainsItsCaughtValueAndSkipsTheEnclosingCall() {
        val terminal = "try { throw original } catch { case caught: Failure => throw advance(caught) }"
        val direct = elaborate(source(terminal))
        val program = elaborate(source("choose($terminal, later(input))"))
        assertEquals(direct.definition, program.definition)
        assertEquals(listOf(advance), effectTargets(program.sir.blocks))

        val outer = assertIs<SirEffectTerminator.Handle>(program.sir.blocks.first().end)
        assertEquals(tag, outer.joinedType)
        val inner = assertIs<SirEffectTerminator.TerminalHandle>(outer.protected.blocks.single().end)
        assertEquals(SirValue.Local(3), assertIs<SirEffectTerminator.Raise>(inner.protected.blocks.single().end).value)
        val (invoke, raise) = inner.handler.blocks
        val advanceCall = assertIs<SirEffectTerminator.Invoke>(invoke.end)
        assertEquals(listOf(SirValue.Local(4)), advanceCall.arguments)
        assertEquals(SirValue.Local(5), assertIs<SirEffectTerminator.Raise>(raise.end).value)
    }

    private val throwBlock = """
        {
            val payload = advance(original)
            throw payload
        }
    """.trimIndent()

    private fun source(protected: String, firstCandidateRight: String = "Other") = SourceFile("AbruptArguments.lym", """
        public inductive class Tag: Type { case mark: Tag }
        public inductive class Other: Type { case mark: Other }
        public inductive class Failure: Type { case stop: Failure }
        public operator("⋆", infixl, 70) fun other(left: Tag, right: $firstCandidateRight): Tag #total = left
        public operator("⋆", infixl, 70) fun choose(left: Other, right: Tag): Tag #total = right
        public fun <A: Type> keep(left: A, right: A): A #total = right
        public fun entry(input: Tag, original: Failure): Tag #nothrow = try {
    """.trimIndent() + "\n" + protected.trimIndent().prependIndent("    ") + "\n" +
        "} catch { case caught: Failure => input }")

    private fun elaborate(input: SourceFile): DeclarationCandidate.EffectProgram {
        val source = parseLogic(input)
        val owner = LymTerm.Const(LName("lym.program.computation.PublishedCode.owner"))
        val workers = mapOf(
            advance to EffectCallSignature(advance, listOf(failure), failure, LymTerm.Const(advance), owner),
            later to EffectCallSignature(later, listOf(tag), tag, LymTerm.Const(later), owner),
        )
        val imports = mapOf(
            "advance" to listOf(LogicNameBinding(advance)),
            "later" to listOf(LogicNameBinding(later)),
        )
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, imports)
        for (declaration in source.declarations.take(3)) {
            val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(family.inductive)
        }
        val signatures = source.declarations.drop(3).dropLast(1).associate { declaration ->
            val function = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkDeclaration(function.definition)
            function.sir.name to function.sir.callSignature
        }
        return assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(source.declarations.last(), kernel,
            checkedCallable = signatures::get, checkedAccessor = { null }, effectCall = workers::get,
            exceptionClass = { if (it == failureName) ExceptionAncestry.EXCEPTION else null },
        ))
    }
}
